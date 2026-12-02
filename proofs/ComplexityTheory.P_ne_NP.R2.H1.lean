import OMAReductions.R_ComplexityTheory_P_ne_NP_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounded witness search. H1 of the streaming reduction in PR #145016. -/
-- Credit: @radmickey

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
license reproduced at the end of this file.
-/

/-
Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.

Adapted from `Comp.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: module-system header and imports,
`MetaMathlibExt` namespaces, Mathlib-pin proof repairs, removal of the source repository's
`Millennium` hypothesis wrapper, the `IsPolyTime` corollaries at the end of this file, and
`iter_none` taken from `MetaMathlibExt.TM2Program`.
-/

/- Adapted here from facebookresearch/atlas-lean at
4cb2be9107fbed087250f680685071443636d17a, MathlibExt/Computability/TuringMachine/
Composition.lean and Program.lean. The local version moves the definitions into
BoundedWitnessReduction.TM2Composition, includes iter_none from Program, and keeps
only the results needed through compComputable. Links to the two upstream files:
https://github.com/facebookresearch/atlas-lean/blob/4cb2be9107fbed087250f680685071443636d17a/MathlibExt/Computability/TuringMachine/Composition.lean
https://github.com/facebookresearch/atlas-lean/blob/4cb2be9107fbed087250f680685071443636d17a/MathlibExt/Computability/TuringMachine/Program.lean
-/


namespace BoundedWitnessReduction.TM2Composition
open Function
theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih



open Turing StateTransition Function

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin
local instance (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

variable (M₁ M₂ : FinTM2)

/-- **Stack indices of the composite machine.** For finite multi-stack Turing machines $M_1$ and
$M_2$ with stack index sets $K_1$ and $K_2$, the stacks of their composite machine are indexed by
the disjoint union $K_1 \sqcup K_2 \sqcup \{\ast\}$: the stacks of $M_1$, the stacks of $M_2$, and
one scratch stack $\ast$. -/
abbrev CK := M₁.K ⊕ M₂.K ⊕ Unit

/-- **Intermediate alphabet of the composite machine.** For a multi-stack Turing machine (a TM2
machine) $M_2$ with input stack $k_0$, this is the alphabet of the symbols on stack $k_0$ of $M_2$.

When a machine $M_1$ is composed with $M_2$, the composite machine uses this alphabet for its
scratch stack and for the symbol held in its control state. -/
abbrev X := M₂.Γ M₂.k₀

/-- **Stack alphabets of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and let $X$ be the alphabet of the input stack of $M_2$. The stacks of their composite
machine are the stacks of $M_1$, the stacks of $M_2$ and one scratch stack. Each stack of $M_1$
keeps its alphabet from $M_1$, each stack of $M_2$ keeps its alphabet from $M_2$, and the scratch
stack has alphabet $X$. -/
abbrev CΓ : CK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => X M₂

/-- **Labels of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines with label sets $\Lambda_1$ and $\Lambda_2$, and let $X$ be the alphabet of the input
stack of $M_2$. The label set of their composite machine is the disjoint union of $\Lambda_1$,
$\Lambda_2$ and two copies of $X \sqcup \{\bot\}$, one for each copy loop: in each copy, $\bot$
labels the step that pops and $x \in X$ labels the step that pushes $x$. -/
abbrev CΛ := M₁.Λ ⊕ M₂.Λ ⊕ (Option (X M₂) ⊕ Option (X M₂))

/-- **States of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines
with internal state sets $\sigma_1$ and $\sigma_2$, and let $X$ be the alphabet of the input stack
of $M_2$. The internal states of their composite machine are the triples in
$\sigma_1 \times \sigma_2 \times (X \sqcup \{\bot\})$: a state of $M_1$, a state of $M_2$, and
either the symbol just popped by a copy loop or $\bot$ when there is none. -/
abbrev Cσ := M₁.σ × M₂.σ × Option (X M₂)

/-- **Pop label of the first copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the first copy-loop part of the label set; the composite program
uses it to pop a symbol from $M_1$'s output stack. -/
abbrev pop1 : CΛ M₁ M₂ := .inr (.inr (.inl none))
/-- **Push labels of the first copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the first copy-loop
part of the label set; the composite program uses it to push $x$ on the scratch stack. -/
abbrev push1 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inl (some x)))
/-- **Pop label of the second copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the second copy-loop part of the label set; the composite program
uses it to pop a symbol from the scratch stack. -/
abbrev pop2 : CΛ M₁ M₂ := .inr (.inr (.inr none))
/-- **Push labels of the second copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the second
copy-loop part of the label set; the composite program uses it to push $x$ on $M_2$'s input
stack. -/
abbrev push2 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inr (some x)))

/-- **Scratch stack of the composite machine.** For multi-stack Turing machines (TM2 machines)
$M_1$ and $M_2$ with stack index types $K_1$ and $K_2$, the composite machine has stack indices
$K_1 \oplus K_2 \oplus \mathrm{Unit}$; its scratch stack is the index given by the unique element
of the $\mathrm{Unit}$ summand. -/
abbrev tmp : CK M₁ M₂ := .inr (.inr ())

/-- **Lifting a statement of the first machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_1$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_1$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_1$'s state reads or updates the component $v_1$ and leaves $v_2$ and $o$ unchanged, a
branch tests $v_1$, a jump to a label $l$ of $M_1$ becomes a jump to the copy of $l$, and
halting becomes a jump to the pop label of the first copy loop, which moves $M_1$'s output. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => pop1 M₁ M₂)

/-- **Lifting a statement of the second machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_2$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_2$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_2$'s state reads or updates the component $v_2$ and leaves $v_1$ and $o$ unchanged, a
branch tests $v_2$, a jump to a label $l$ of $M_2$ becomes a jump to the copy of $l$, and
halting stays halting. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (φ : M₁.Γ M₁.k₁ → X M₂)

/-- **The program of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and $\varphi$ a map from $M_1$'s output alphabet to $M_2$'s input alphabet. At a label
of $M_1$ or of $M_2$ the composite program runs the lifted statement of that machine at that
label. At the pop label of the first copy loop it pops $M_1$'s output stack, stores the image
under $\varphi$ of the popped symbol (or nothing) in the third state component, and jumps to the
push label of the first loop for that image, or to the pop label of the second loop if the
stack was empty. At the push label of the first loop for $x$ it pushes $x$ on the scratch stack
and jumps to the first pop label. At the pop label of the second loop it pops the scratch
stack, stores the popped symbol (or nothing) in the third state component, and jumps to the
push label of the second loop for that symbol, or to the copy of $M_2$'s main label if the
scratch stack was empty. At the push label of the second loop for $x$ it pushes $x$ on $M_2$'s
input stack and jumps to the second pop label. -/
def prog : CΛ M₁ M₂ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr (.inl none)) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map φ))
        (.goto fun s => match s.2.2 with
          | some x => push1 M₁ M₂ x
          | none => pop2 M₁ M₂)
  | .inr (.inr (.inl (some x))) =>
      .push (tmp M₁ M₂) (fun _ => x) (.goto fun _ => pop1 M₁ M₂)
  | .inr (.inr (.inr none)) =>
      .pop (tmp M₁ M₂) (fun s o => (s.1, s.2.1, o))
        (.goto fun s => match s.2.2 with
          | some x => push2 M₁ M₂ x
          | none => .inr (.inl M₂.main))
  | .inr (.inr (.inr (some x))) =>
      .push (.inr (.inl M₂.k₀)) (fun _ => x) (.goto fun _ => pop2 M₁ M₂)

/-- **The composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines, let $X$ be
the alphabet of the input stack of $M_2$, and let $\varphi$ map the output alphabet of $M_1$ to $X$.
The composite machine has the stacks of $M_1$, the stacks of $M_2$ and one scratch stack with
alphabet $X$; its input stack is that of $M_1$ and its output stack is that of $M_2$. It starts
at the main label of $M_1$, in the state made of the initial states of $M_1$ and $M_2$ and no held
symbol. It runs $M_1$; when $M_1$ halts, it pops the output stack of $M_1$ onto the scratch stack,
translating each symbol by $\varphi$, then pops the scratch stack onto the input stack of $M_2$,
then runs $M_2$ from its main label, and it halts when $M_2$ halts. -/
noncomputable def compTM : FinTM2 where
  K := CK M₁ M₂
  k₀ := .inl M₁.k₀
  k₁ := .inr (.inl M₂.k₁)
  Γ := CΓ M₁ M₂
  Λ := CΛ M₁ M₂
  main := .inl M₁.main
  σ := Cσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ φ

/- ### Stacks of the composite machine -/

/-- **Assembling the stacks of the composite machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, contents $S_1$ for the stacks of $M_1$, contents $S_2$ for the stacks of $M_2$,
and a list $t$ of symbols of $M_2$'s input alphabet, the stack contents of their composite
machine put $S_1(k)$ on the copy of each stack $k$ of $M_1$, $S_2(k)$ on the copy of each stack
$k$ of $M_2$, and $t$ on the scratch stack. -/
def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    ∀ k : CK M₁ M₂, List (CΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

variable {M₁ M₂}

theorem update_mkStk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inl k) x = mkStk M₁ M₂ (update S₁ k x) S₂ t := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inr (.inl k)) x = mkStk M₁ M₂ S₁ (update S₂ k x) t := by
  funext k'
  rcases k' with k' | k' | u
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_tmp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (x : List (X M₂)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (tmp M₁ M₂) x = mkStk M₁ M₂ S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/- ### Simulating one statement of `M₁` or `M₂` -/

/-- **Composite label of an $M_1$ label.** A label $l$ of $M_1$ is sent to $l$ viewed as a label of
the $M_1$ part of the composite of $M_1$ and $M_2$, and the halted label is sent to the label that
pops $M_1$'s output stack, which starts the first copy loop. -/
def lab₁ : Option M₁.Λ → CΛ M₁ M₂
  | some l => .inl l
  | none => pop1 M₁ M₂

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option (X M₂)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨some (lab₁ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ t⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₁, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => .inr (.inl l)), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk t⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | peek k f q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | load a q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₂, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

/- ### Phase embeddings and one-step simulation -/

/-- **Embedding of $M_1$'s configurations into the composite machine.** A configuration $c$ of $M_1$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_1$ part, or the label that pops $M_1$'s output stack (the start of the
first copy loop) if $c$ is halted, whose state is $(v, q_2, \mathrm{none})$ with $v$ the state of
$c$ and $q_2$ the initial state of $M_2$, and whose stacks are the stacks of $c$ on $M_1$'s stacks,
with $M_2$'s stacks and the scratch stack empty. -/
def emb₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨some (lab₁ c.l), (c.var, M₂.initialState, none), mkStk M₁ M₂ c.stk (fun _ => []) []⟩

/-- **Embedding of $M_2$'s configurations into the composite machine.** A configuration $c$ of $M_2$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_2$ part (halted if $c$ is halted), whose state is
$(q_1, v, \mathrm{none})$ with $q_1$ the initial state of $M_1$ and $v$ the state of $c$, and whose
stacks are the stacks of $c$ on $M_2$'s stacks, with $M_1$'s stacks and the scratch stack
empty. -/
def emb₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk []⟩

theorem step_emb₁ {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ} (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₁ c) = some (emb₁ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]
    rfl

theorem step_emb₂ {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ} (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₂ c) = some (emb₂ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₂, Option.map_some, TM2.step, prog]
    rw [stepAux_lift₂]

theorem iter_step {σ : Type} {f : σ → Option σ} {c c' : σ} (h : f c = some c') (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

/-- **Simulation transports runs.** Let $f : \alpha \to \mathrm{Option}\,\alpha$ and
$g : \beta \to \mathrm{Option}\,\beta$ be partial step functions (a value $\mathrm{none}$ means
halting) and $e : \alpha \to \beta$ a map such that $f(c) = c'$ implies $g(e(c)) = e(c')$ for all
$c, c'$. Then for every $n$ and all $c, d \in \alpha$, if $n$ steps of $f$ starting from $c$ end
at $d$, then $n$ steps of $g$ starting from $e(c)$ end at $e(d)$.

Halted configurations are absorbing, so every intermediate configuration of such a run is live. -/
theorem iter_sim {α β : Type} {f : α → Option α} {g : β → Option β} (e : α → β)
    (H : ∀ c c', f c = some c' → g (e c) = some (e c')) :
    ∀ (n : ℕ) (c d : α), (flip bind f)^[n] (some c) = some d →
      (flip bind g)^[n] (some (e c)) = some (e d) := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h ⊢
      rw [h]
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind f)^[n] (f c) = some d at h
      cases hc : f c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          rw [iter_step (H c c' hc)]
          exact ih c' d h

/- ### The copy loops -/

section copy

variable (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k))
  (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))

theorem step_pop1_cons (y : M₁.Γ M₁.k₁) (ys : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = y :: ys) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (push1 M₁ M₂ (φ y)), (v₁, v₂, some (φ y)),
        mkStk M₁ M₂ (update S₁ M₁.k₁ ys) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_pop1_nil (hy : S₁ M₁.k₁ = []) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none), mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_push1 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push1 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop1 M₁ M₂), s, mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_cons (x : X M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ =
      some ⟨some (push2 M₁ M₂ x), (v₁, v₂, some x), mkStk M₁ M₂ S₁ S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_nil :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ []⟩ =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ S₁ S₂ []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_push2 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push2 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), s, mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (x :: S₂ M₂.k₀)) t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inr]

end copy

/-- **First copy loop of the composite machine.** Consider the composite program of machines $M_1$
and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops $M_1$'s output
stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks holding $S_2$,
the scratch stack holding $t$, and $M_1$'s output stack holding the list $y$. Then after exactly
$2|y| + 1$ steps it is at the label that pops the scratch stack, with state
$(v_1, v_2, \mathrm{none})$, $M_1$'s output stack empty and its other stacks unchanged, $M_2$'s
stacks still $S_2$, and the scratch stack holding the reverse of the list obtained by applying
$\varphi$ to each symbol of $y$, followed by $t$. -/
theorem copy₁ (ys : List (M₁.Γ M₁.k₁)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (hy : S₁ M₁.k₁ = ys) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * ys.length + 1]
        (some ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none),
        mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ ((ys.map φ).reverse ++ t)⟩ := by
  induction ys generalizing o S₁ t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop1_nil φ v₁ v₂ o S₁ S₂ t hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop1_cons φ v₁ v₂ o S₁ S₂ t y ys hy), iter_step (step_push1 φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-- **Second copy loop of the composite machine.** Consider the composite program of machines
$M_1$ and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops the
scratch stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks
holding $S_2$, and the scratch stack holding the list $t$. Then after exactly $2|t| + 1$ steps it
is at the start label of $M_2$, with state $(v_1, v_2, \mathrm{none})$, $M_1$'s stacks still
$S_1$, $M_2$'s input stack holding the reverse of $t$ followed by its previous contents, $M_2$'s
other stacks unchanged, and the scratch stack empty. -/
theorem copy₂ (t : List (X M₂)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * t.length + 1]
        (some ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none),
        mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (t.reverse ++ S₂ M₂.k₀)) []⟩ := by
  induction t generalizing o S₂ with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop2_nil φ v₁ v₂ o S₁ S₂)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop2_cons φ v₁ v₂ o S₁ S₂ t x), iter_step (step_push2 φ _ _ _ _ _), ih]
      simp [update_idem]

/- ### Output length is bounded by input length plus pushes -/

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- **Number of push instructions in a TM2 statement.** For a statement $q$ of a multi-stack
Turing machine (Mathlib's TM2 model), this is the number of push nodes in $q$: a push node counts
$1$ plus the count of its continuation; peek, pop and load nodes count as their continuation; a
branch counts the sum of its two branches; goto and halt count $0$.

It is an upper bound on the number of symbols pushed in one step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- **Push bound of a finite multi-stack Turing machine.** For a finite multi-stack Turing
machine $M$ (Mathlib's TM2 model with finitely many labels), the push bound of $M$ is the sum,
over all labels $l$ of $M$, of the number of push instructions in the statement that $M$
assigns to $l$.

No stack of $M$ grows by more than the push bound in a single step. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply] at h
      change (flip bind M.step)^[n] (M.step c) = some d at h
      cases hc : M.step c with
      | none => rw [hc, iter_none] at h; cases h
      | some c' =>
          rw [hc] at h
          have h₁ := ih c' d h
          have h₂ := length_step M k hc
          rw [Nat.mul_succ]
          omega

/- ### Monotonicity of `Polynomial ℕ` evaluation -/

/-- **Evaluation of a natural-number polynomial is monotone.** For every polynomial $p$ with
coefficients in $\mathbb{N}$ and all natural numbers $a \le b$, we have $p(a) \le p(b)$. -/
theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/- ### Initial and halting configurations -/

/-- **Stacks of the initial configuration are no longer than the input.** Let $M$ be a finite
multi-stack Turing machine (Mathlib's TM2 model with finitely many stacks, function labels and
internal states, and a finite input alphabet) with input stack $k_0$, and let $l$ be a list of
symbols from the alphabet of stack $k_0$. Then for every stack $k$ of $M$, the stack $k$ in the
initial configuration of $M$ on input $l$ has length at most the length of $l$.

The initial configuration holds $l$ on stack $k_0$ and leaves every other stack empty. -/
theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem update_haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    update (haltList M l).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

theorem update_nil_eq_initList (M : FinTM2) (l : List (M.Γ M.k₀)) :
    update (fun _ => []) M.k₀ l = (initList M l).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem initList_compTM (l : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ φ) l = emb₁ (initList M₁ l) := by
  simp only [initList, emb₁, lab₁]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M₁.k₀
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

theorem haltList_compTM (l : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ φ) l = emb₂ (haltList M₂ l) := by
  simp only [haltList, emb₂, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M₂.k₁
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

/- ### The composition theorem -/

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- **Symbol translation between composed machines.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ and $h_2$ one of $g : \beta \to \gamma$, where $\beta$ is
encoded by lists over an alphabet $\Gamma_\beta$. A symbol $y$ of the output-stack alphabet of
$h_1$'s machine is sent to the symbol of the input-stack alphabet of $h_2$'s machine that
corresponds, under $h_2$'s input alphabet bijection with $\Gamma_\beta$, to the letter that $y$
corresponds to under $h_1$'s output alphabet bijection with $\Gamma_\beta$. -/
def glue (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    h₁.tm.Γ h₁.tm.k₁ → X h₂.tm :=
  fun y => h₂.inputAlphabet.symm (h₁.outputAlphabet y)

/-- **Intermediate length bound of the composite machine.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with polynomial time bound $p_1 \in \mathbb{N}[X]$, and let
$c$ be the push bound of the machine of $h_1$. This is the polynomial
$X + c\,p_1 \in \mathbb{N}[X]$.

Evaluated at the length $n$ of an input, its value $n + c\,p_1(n)$ bounds the length of the
intermediate string that the machine of $h_1$ writes for the composite machine. -/
noncomputable def midPoly (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (pushBound h₁.tm) * h₁.time

/-- **Time bound of the composite machine.** Let $p_1, p_2 \in \mathbb{N}[X]$ be the polynomial time
bounds of a machine $M_1$ computing $f$ and a machine $M_2$ computing $g$, and let $c$ be the sum,
over the labels of $M_1$, of the number of push instructions in the statement at that label. The
composite time bound is the polynomial $p_1 + 4(X + c\,p_1) + 2 + p_2 \circ (X + c\,p_1)$.

The two copy loops take $2m + 1$ steps each on an intermediate string of length
$m \le n + c\,p_1(n)$, where $n$ is the input length. -/
noncomputable def compTime (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 + h₂.time.comp (midPoly h₁)

/-- **The composite machine computes the composite function in time.** Let $M_1$ compute
$f : \alpha \to \beta$ in polynomial time from the encoding $e_\alpha$ to $e_\beta$, and let $M_2$
compute $g : \beta \to \gamma$ in polynomial time from $e_\beta$ to $e_\gamma$. For every
$a \in \alpha$, let $n$ be the length of $e_\alpha(a)$ and $T$ the composite time bound. Started on
$e_\alpha(a)$, written in the input alphabet of $M_1$, the composite machine of $M_1$ and $M_2$
(with the glue map from output symbols of $M_1$ to input symbols of $M_2$) reaches within
$T(n)$ steps the halted configuration whose output stack holds $e_\gamma(g(f(a)))$, written in the
output alphabet of $M_2$, whose other stacks are empty and whose internal state is the initial
one. -/
noncomputable def compOutputs (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) (a : α) :
    TM2OutputsInTime (compTM h₁.tm h₂.tm (glue h₁ h₂))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map h₂.outputAlphabet.invFun (eγ (g (f a)))))
      ((compTime h₁ h₂).eval (eα a).length) := by
  let φ := glue h₁ h₂
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map h₂.inputAlphabet.invFun (eβ (f a))
  let out := List.map h₂.outputAlphabet.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun (f a)
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind h₂.tm.step)^[s₂] (some (initList h₂.tm inp₂)) =
      some (haltList h₂.tm out) at e₂
  -- Phase 1: run `M₁`.
  have P₁ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₁]
      (some (emb₁ (M₂ := h₂.tm) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := h₂.tm)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  -- Copy loop 1.
  have P₂ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  -- Copy loop 2, ending in `M₂`'s initial configuration.
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, glue, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  -- Phase 2: run `M₂`.
  have P₄ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList h₂.tm out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) +
    s₁, ?_⟩, ?_⟩
  · change (flip bind (compTM h₁.tm h₂.tm φ).step)^[_]
        (some (initList (compTM h₁.tm h₂.tm φ) inp)) =
      Option.map (haltList (compTM h₁.tm h₂.tm φ)) (some out)
    rw [initList_compTM]; simp only [Option.map]; rw [haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, iterate_add_apply]
    erw [P₁, P₂, P₃, P₄]
    rfl
  · -- Time bound.
    change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    change s₂ ≤ h₂.time.eval (eβ (f a)).length at hs₂
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono h₂.time hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- **The composite polynomial-time TM2 computation.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with respect to encodings $e_\alpha$ and $e_\beta$, and
let $h_2$ be one of $g : \beta \to \gamma$ with respect to $e_\beta$ and $e_\gamma$. This is the
polynomial-time TM2 computation of $g \circ f$ with respect to $e_\alpha$ and $e_\gamma$ whose
machine is the composite machine of the machines of $h_1$ and $h_2$ with the glue map between
them, whose input alphabet bijection is that of $h_1$, whose output alphabet bijection is that of
$h_2$, and whose time bound is the composite time bound of $h_1$ and $h_2$.

It witnesses that polynomial-time TM2 computability is closed under composition. -/
noncomputable def compComputable (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h₁.tm h₂.tm (glue h₁ h₂)
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compTime h₁ h₂
  outputsFun := compOutputs h₁ h₂

end main

end BoundedWitnessReduction.TM2Composition

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

/-
# Поиск ограниченного свидетельства по префиксам

Теорема `BoundedWitnessReduction.PrefixVerifier.prefixQueriesInNP` строит верификатор
в модели FinTM2. Теорема `BoundedWitnessReduction.boundedSearch_of_local_and_iteration`
сводит H1 из PR #145016 к двум оставшимся утверждениям о времени вычислений.
-/

/- Two sufficient obligations for H1 of the streaming reduction in PR 145016.
The query uses unary fuel. An empty output means failure; a leading true tags
the witness, including the empty witness. -/

namespace BoundedWitnessReduction

open ComplexityTheory
abbrev Word := List Bool
abbrev Verifier := Word × Word → Bool

def extendsTo (test : Word → Bool) (bits : Word) (fuel : Nat) : Prop :=
  ∃ tail : Word, tail.length ≤ fuel ∧ test (bits ++ tail) = true

def queryWord (x bits : Word) (fuel : Nat) : Word :=
  BitstringEncoding.bitEncode (x, bits, List.replicate fuel false)

private theorem encodedLength (w : Word) : (BitstringEncoding.bitEncode w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (BitstringEncoding.bitEncode w).length + 1 + 1 + 1 = 3*(w.length+1)
    omega

theorem query_length (x p : Word) (k : Nat) :
    (queryWord x p k).length = 6*x.length + 6*p.length + 3*k + 2 := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode p) ++
    BitstringEncoding.bitEncode (List.replicate k false))).length = _
  simp only [List.length_append, BitstringEncoding.length_delimit, encodedLength, List.length_replicate]
  omega

theorem query_size_bound (x p budget : Word) (k : Nat) (within : p.length + k ≤ budget.length) :
    (queryWord x p k).length ≤ 2*(BitstringEncoding.bitEncode (x,budget)).length := by
  change (queryWord x p k).length ≤ 2 * (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)
    ++ BitstringEncoding.bitEncode budget).length
  simp only [query_length, List.length_append, BitstringEncoding.length_delimit, encodedLength]
  omega

def descend (test : Word → Bool) (query : Word → Nat → Bool) : Nat → Word → Word
  | 0, bits => bits
  | k+1, bits =>
    if test bits then bits
    else if query (bits ++ [false]) k then descend test query k (bits ++ [false])
    else descend test query k (bits ++ [true])

private theorem split_extensions {test : Word → Bool} {p : Word} {k : Nat}
    (existsMatch : extendsTo test p (k+1)) (miss : test p ≠ true) :
    extendsTo test (p ++ [false]) k ∨ extendsTo test (p ++ [true]) k := by
  obtain ⟨_ | ⟨b,tail⟩, size, found⟩ := existsMatch
  · exact (miss (by simpa using found)).elim
  · have ht : tail.length ≤ k := by simpa using size
    cases b
    · exact Or.inl ⟨tail, ht, by simpa [List.append_assoc] using found⟩
    · exact Or.inr ⟨tail, ht, by simpa [List.append_assoc] using found⟩

theorem descend_correct (test : Word → Bool) (query : Word → Nat → Bool)
    (correct : ∀ p k, query p k = true ↔ extendsTo test p k)
    (k : Nat) (p : Word) (existsMatch : extendsTo test p k) :
    let w := descend test query k p
    w.length ≤ p.length + k ∧ test w = true := by
  induction k generalizing p with
  | zero =>
    obtain ⟨tail, ht, found⟩ := existsMatch
    have hnil : tail = [] := by simpa using ht
    simpa [descend, hnil] using found
  | succ k ih =>
    by_cases hit : test p = true
    · simp [descend, hit]
    · obtain branches := split_extensions existsMatch hit
      by_cases left : query (p ++ [false]) k = true
      · simpa [descend, hit, left, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (p ++ [false]) ((correct _ _).mp left)
      · have right := branches.resolve_left (fun h => left ((correct _ _).mpr h))
        simpa [descend, hit, left, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (p ++ [true]) right

def finder (R : Verifier) (oracle : DecisionProblem) (input : Word × Word) : Word :=
  let test := fun w => R (input.1,w)
  let query := fun p k => oracle (queryWord input.1 p k)
  let k := input.2.length
  if query [] k then true :: descend test query k [] else []

/-- Prove membership in NP of one language of bounded prefix queries per verifier. -/
def PrefixQueriesInNP : Prop :=
  ∀ R : Verifier, IsPolyTime R → ∃ oracle : DecisionProblem, oracle ∈ NP ∧
    ∀ x p k, oracle (queryWord x p k) = true ↔ extendsTo (fun w => R (x,w)) p k

/-- Implement this specific unary-fuel loop on the pinned FinTM2 machine, with
    polynomial time for any two polynomial-time subroutines. -/
def FinderPolyTime : Prop :=
  ∀ (R : Verifier) (oracle : DecisionProblem), IsPolyTime R → IsPolyTime oracle →
    IsPolyTime (finder R oracle)

theorem search_of_prefix_and_loop (prefixInNP : PrefixQueriesInNP) (loop : FinderPolyTime)
    (decision : ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) :
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) := by
  intro R hR
  obtain ⟨oracle,hNP,spec⟩ := prefixInNP R hR
  refine ⟨finder R oracle, loop R oracle hR (decision oracle hNP), ?_⟩
  intro x budget
  have root := spec x [] budget.length
  simp only [extendsTo, List.nil_append] at root
  by_cases hit : oracle (queryWord x [] budget.length) = true
  · have result := descend_correct _ _ (spec x) budget.length [] ((spec x [] _).mp hit)
    simp only [List.length_nil, Nat.zero_add] at result
    refine ⟨by simp [finder, hit, root.mp hit], fun _ => ⟨_, result.1, result.2, ?_⟩⟩
    simp [finder, hit]
  · have noWitness := mt root.mpr hit
    have failed : finder R oracle (x,budget) = [] := by simp [finder, hit]
    exact ⟨⟨fun _ => noWitness, fun _ => failed⟩, fun h => (h failed).elim⟩

end BoundedWitnessReduction

/- Prefix-query verification for the exact encoding in BoundedWitnessReduction.
A malformed query still denotes some pair of inputs to the original verifier.
The prefix-query specification only constrains canonical queries. -/

namespace BoundedWitnessReduction
namespace PrefixVerifier

open ComplexityTheory

def singleBit (b : Bool) : Word := [true,b,false]
def fieldBit (b : Bool) : Word := [true,true,true,b,true,false]
def encode (s : Word) : Word := BitstringEncoding.bitEncode s
def frame (s rest : Word) : Word := BitstringEncoding.delimit (encode s) ++ rest

theorem encode_cons (b : Bool) (s : Word) : encode (b::s) = singleBit b ++ encode s := rfl
theorem frame_cons (b : Bool) (s rest : Word) :
    frame (b::s) rest = fieldBit b ++ frame s rest := rfl

theorem encode_append (a b : Word) : encode (a ++ b) = encode a ++ encode b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [encode_cons, ih, List.append_assoc]

def readField (q : Word) : Word × Word :=
  match q with
  | [] => ([],[])
  | false :: t => ([],t)
  | true :: t =>
    let r := readField (t.drop 5)
    ((t[2]?).getD false :: r.1, r.2)
termination_by q.length
decreasing_by simp

theorem read_frame (s rest : Word) : readField (frame s rest) = (s,rest) := by
  induction s with
  | nil => rw [show frame [] rest = false :: rest from rfl, readField]
  | cons b t ih =>
    rw [frame_cons, show fieldBit b ++ frame t rest =
        true :: true :: true :: b :: true :: false :: frame t rest from rfl, readField]
    simpa using congrArg (fun r : Word × Word => (b :: r.1, r.2)) ih

theorem read_bounds (q : Word) :
    (readField q).1.length + (readField q).2.length ≤ q.length := by
  rcases q with _ | ⟨_ | _,t⟩
  · simp [readField]
  · simp [readField]
  · have ih := read_bounds (t.drop 5)
    have bound : (t.drop 5).length ≤ t.length := by simp
    rw [readField]
    change (readField (t.drop 5)).1.length + 1 + (readField (t.drop 5)).2.length ≤ t.length+1
    omega
termination_by q.length
decreasing_by simp

def fuelCount (q : Word) := (q.length+2)/3

def prepare (input : Word × Word) : Word × Word :=
  let x := readField input.1
  let p := readField x.2
  (x.1, p.1 ++ input.2.take (fuelCount p.2))

theorem prepare_canonical (x p tail : Word) (k : Nat) :
    prepare (queryWord x p k,tail) = (x,p ++ tail.take k) := by
  change (let a := readField (frame x (frame p (encode (List.replicate k false))))
          let b := readField a.2
          (a.1, b.1 ++ tail.take (fuelCount b.2))) = _
  simp only [read_frame]
  have hlen : ∀ s : Word, (encode s).length = 3*s.length := by
    intro s
    induction s with
    | nil => rfl
    | cons b t ih => rw [encode_cons, List.length_append, ih]; change 3 + _ = _; simp; omega
  congr 2
  simp [fuelCount, hlen, Nat.mul_add_div]

/-- The sole remaining machine obligation for this implementation. -/
def WrapsVerifier : Prop :=
  ∀ R : Verifier, IsPolyTime R → IsPolyTime (fun z => R (prepare z))

theorem prefixQueries_of_wrapper (wrap : WrapsVerifier) : PrefixQueriesInNP := by
  classical
  intro R hR
  let oracle : DecisionProblem := fun q =>
    decide (∃ w : Word, w.length ≤ q.length ∧ R (prepare (q,w)) = true)
  refine ⟨oracle, ⟨Polynomial.X, fun z => R (prepare z), wrap R hR, ?_⟩, ?_⟩
  · intro q; simp [oracle]
  · intro x p k
    simp only [oracle, decide_eq_true_eq, extendsTo, prepare_canonical]
    constructor
    · rintro ⟨w,_,good⟩
      exact ⟨w.take k, by simp, good⟩
    · rintro ⟨tail,ht,good⟩
      refine ⟨tail, ?_, ?_⟩
      · rw [query_length]; omega
      · simpa [List.take_of_length_le ht] using good

end PrefixVerifier
end BoundedWitnessReduction

/- A FinTM2 front end for bounded prefix queries. Its private stacks hold
the encoded input, the reversed output, and one marker per remaining bit.
The original verifier starts with clean stacks and its own initial state.
The verifier embedding and run composition adapt the project's checked
proof in proofs/ComplexityTheory.P_subset_BPP.lean. -/

namespace BoundedWitnessReduction.PrefixVerifier.Machine
open Turing Computability ComplexityTheory

inductive Tape | inp | rev | tokens deriving DecidableEq
inductive Phase | first | second | count | cert | clear | move deriving DecidableEq
instance : Fintype Tape := ⟨{.inp,.rev,.tokens}, by rintro (_|_|_) <;> simp⟩
instance : Fintype Phase := ⟨{.first,.second,.count,.cert,.clear,.move}, by rintro (_|_|_|_|_|_) <;> simp⟩

def Run {α : Type} (step : α → Option α) (a b : α) (bound : Nat) : Prop :=
  ∃ t ≤ bound, (flip bind step)^[t] (some a) = some b

theorem Run.one {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) : Run f a b 1 :=
  ⟨1,le_rfl,h⟩

theorem Run.trans {α : Type} {f : α → Option α} {a b c : α} {i j : Nat}
    (h : Run f a b i) (g : Run f b c j) : Run f a c (i+j) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hg⟩ := g
  exact ⟨l+k, by omega, by rw [Function.iterate_add_apply,he,hg]⟩

theorem Run.mono {α : Type} {f : α → Option α} {a b : α} {i j : Nat}
    (h : Run f a b i) (hij : i ≤ j) : Run f a b j :=
  let ⟨t,ht,he⟩ := h; ⟨t,ht.trans hij,he⟩

variable (M : FinTM2)
abbrev Γ : Tape ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev Stmt := TM2.Stmt (Γ M) (M.Λ ⊕ Phase) (M.σ × Option Bool)
abbrev Store := ∀ k, List (M.Γ k)

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → Stmt M
  | .push k f q => .push (.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o,v.2)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o,v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1,v.2)) (liftStmt q)
  | .branch f p q => .branch (fun v => f v.1) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

def put (bits : Word) (k : Stmt M) : Stmt M :=
  bits.foldr (fun b c => .push (.inl .rev) (fun _ => b) c) k

def jump (p : Phase) : Stmt M := .load (fun v => (v.1,none)) (.goto fun _ => .inr p)
def skipIn (c : Stmt M) : Stmt M := .pop (.inl .inp) (fun v _ => v) c
def popIn (c : Stmt M) : Stmt M := .pop (.inl .inp) (fun v o => (v.1,o)) c

-- Decode one six-bit slot in the outer self-delimited field. At its end
-- the separator remains available to the next phase.
def getQ (c : Stmt M) : Stmt M :=
  .peek (.inl .inp) (fun v o => (v.1,o)) <|
    .branch (fun v => v.2 == some true)
      (skipIn M (skipIn M (skipIn M (popIn M (skipIn M (skipIn M c))))))
      (.load (fun v => (v.1,none)) c)

def field (first : Bool) : Stmt M :=
  let more := jump M (if first then .first else .second)
  let emit := fun b => put M (if first then fieldBit b else singleBit b) (getQ M (getQ M more))
  let finish := if first then put M [false] (jump M .second) else jump M .count
  getQ M (.branch (fun v => v.2 == some true)
    (getQ M (getQ M (getQ M (.branch (fun v => v.2 == some true) (emit true) (emit false)))))
    finish)

def useToken (b : Bool) : Stmt M :=
  skipIn M <| .pop (.inl .tokens) (fun v o => (v.1,o)) <|
    .branch (fun v => v.2.isSome) (put M (singleBit b) (jump M .cert)) (jump M .cert)

variable (e : M.Γ M.k₀ ≃ Bool)

def prog : M.Λ ⊕ Phase → Stmt M
  | .inl l => liftStmt M (M.m l)
  | .inr .first => field M true
  | .inr .second => field M false
  | .inr .count => getQ M <| .branch (fun v => v.2.isSome)
      (.push (.inl .tokens) (fun _ => true) (getQ M (getQ M (jump M .count))))
      (skipIn M (jump M .cert))
  | .inr .cert => popIn M <| .branch (fun v => v.2.isSome)
      (popIn M (.branch (fun v => v.2 == some true) (useToken M true) (useToken M false)))
      (jump M .clear)
  | .inr .clear => .pop (.inl .tokens) (fun v o => (v.1,o)) <|
      .branch (fun v => v.2.isSome) (jump M .clear) (jump M .move)
  | .inr .move => .pop (.inl .rev) (fun v o => (v.1,o)) <|
      .branch (fun v => v.2.isSome)
        (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) (jump M .move))
        (.load (fun v => (v.1,none)) (.goto fun _ => .inl M.main))

def tm : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Tape ⊕ M.K, k₀ := .inl .inp, k₁ := .inr M.k₁, Γ := Γ M,
    Λ := M.Λ ⊕ Phase, main := .inr .first, σ := M.σ × Option Bool,
    initialState := (M.initialState,none), Γk₀Fin := inferInstanceAs (Fintype Bool), m := prog M e }

def mem (i r u : Word) (s : Store M) : ∀ k : Tape ⊕ M.K, List (Γ M k)
  | .inl .inp => i | .inl .rev => r | .inl .tokens => u | .inr k => s k

variable {M e}
@[simp] theorem upd_input (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .inp) v = mem M v r u s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_rev (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .rev) v = mem M i v u s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_tokens (i r u : Word) (s : Store M) (v : Word) :
    Function.update (mem M i r u s) (.inl .tokens) v = mem M i r v s := by
  funext k; rcases k with (_|_|_) | k <;> simp [Function.update,mem]
@[simp] theorem upd_old (i r u : Word) (s : Store M) (k : M.K) (v : List (M.Γ k)) :
    Function.update (mem M i r u s) (.inr k) v = mem M i r u (Function.update s k v) := by
  funext j
  rcases j with (_|_|_) | j
  all_goals first | rfl | skip
  by_cases h : j = k
  · subst h; simp [mem]
  · simp [Function.update,mem,h]

def cfg (p : Phase) (i r u : Word) (s : Store M) : (tm M e).Cfg :=
  ⟨some (.inr p), (M.initialState,none), mem M i r u s⟩

def liftCfg (c : M.Cfg) : (tm M e).Cfg := ⟨c.l.map .inl,(c.var,none),mem M [] [] [] c.stk⟩

theorem lift_aux (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Store M) :
    TM2.stepAux (liftStmt M q) (v,none) (mem M [] [] [] s) = liftCfg (e := e) (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push _ _ _ ih | pop _ _ _ ih => simp only [liftStmt,TM2.stepAux,upd_old]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [liftStmt,TM2.stepAux]; exact ih _ _
  | branch f _ _ h₁ h₂ => simp only [liftStmt,TM2.stepAux,h₁,h₂]; cases f v <;> rfl
  | goto | halt => rfl

theorem lift_step (c : M.Cfg) : (tm M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l,v,s⟩
  · rfl
  · change some (TM2.stepAux (liftStmt M (M.m l)) (v,none) (mem M [] [] [] s)) = _
    rw [lift_aux (e := e)]; rfl

theorem lift_iter (n : Nat) (c : Option M.Cfg) :
    (flip bind (tm M e).step)^[n] (c.map liftCfg) = ((flip bind M.step)^[n] c).map liftCfg := by
  apply ((Function.Semiconj.iterate_right ?_ n) c).symm
  rintro (_ | a)
  · rfl
  · exact (lift_step a).symm

theorem halt_lift (v : List (M.Γ M.k₁)) :
    liftCfg (e := e) (haltList M v) = haltList (tm M e) v := by
  simp only [liftCfg,haltList]; congr 1; funext k
  rcases k with (_|_|_) | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h; simp only [mem]; split
      · split
        · rfl
        · rename_i hne; exact absurd rfl hne
      · rename_i hne; exact absurd trivial hne
    · simp only [mem,dif_neg h]; split
      · rename_i he; exact absurd (Sum.inr_injective (he : (Sum.inr k : Tape ⊕ M.K) = .inr M.k₁)) h
      · rfl

theorem call_verifier {a : List (M.Γ M.k₀)} {b : List (M.Γ M.k₁)} {t : Nat}
    (h : TM2OutputsInTime M a (some b) t) :
    Run (tm M e).step (liftCfg (initList M a)) (haltList (tm M e) b) t := by
  obtain ⟨⟨j,hj⟩,hle⟩ := h
  refine ⟨j,hle,?_⟩
  change (flip bind (tm M e).step)^[j] ((some (initList M a)).map liftCfg) = _
  rw [lift_iter, hj]
  exact congrArg some (halt_lift b)

@[simp] theorem inpMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .inp) = i := rfl
@[simp] theorem revMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .rev) = r := rfl
@[simp] theorem tokMem (i r u : Word) (s : Store M) : mem M i r u s (.inl .tokens) = u := rfl
@[simp] theorem oldMem (i r u : Word) (s : Store M) (k : M.K) : mem M i r u s (.inr k) = s k := rfl

theorem getQ_spec (c : Stmt M) (v : M.σ) (o : Option Bool) (q rest r u : Word) (s : Store M) :
    TM2.stepAux (getQ M c) (v,o) (mem M (frame q rest) r u s) =
    TM2.stepAux c (v,q[0]?) (mem M (frame (q.drop 1) rest) r u s) := by
  cases q with
  | nil =>
    change TM2.stepAux (getQ M c) (v,o) (mem M (false :: rest) r u s) = _
    simp [getQ,TM2.stepAux,frame,encode]; rfl
  | cons b t =>
    rw [frame_cons]
    simp [getQ,skipIn,popIn,fieldBit,TM2.stepAux]

theorem put_spec (bits : Word) (c : Stmt M) (v : M.σ × Option Bool) (i r u : Word) (s : Store M) :
    TM2.stepAux (put M bits c) v (mem M i r u s) =
    TM2.stepAux c v (mem M i (bits.reverse ++ r) u s) := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih =>
    change TM2.stepAux (.push (.inl .rev) (fun _ => b) (put M bs c)) _ _ = _
    simp [TM2.stepAux,ih,List.reverse_cons,List.append_assoc]

theorem front_step (p : Phase) (i r u : Word) (s : Store M) :
    (tm M e).step (cfg p i r u s) =
    some (TM2.stepAux (prog M e (.inr p)) (M.initialState,none) (mem M i r u s)) := rfl

end BoundedWitnessReduction.PrefixVerifier.Machine

/- Correctness and running time of the prefix verifier's preprocessing phases. -/
namespace BoundedWitnessReduction.PrefixVerifier.Machine
open Turing Computability ComplexityTheory

variable {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool}

def fieldLabel (f : Bool) : Phase := if f then .first else .second
def afterField (f : Bool) : Phase := if f then .second else .count
def fieldBytes (f : Bool) (s : Word) : Word := if f then frame s [] else encode s
def oneFieldBit (f b : Bool) := if f then fieldBit b else singleBit b

theorem bytes_cons (f b : Bool) (s : Word) :
    fieldBytes f (b::s) = oneFieldBit f b ++ fieldBytes f s := by cases f <;> rfl

private theorem finish_field (f : Bool) (q rest out tok : Word) (s : Store M)
    (h : q = [] ∨ ∃ t, q = false :: t) :
    Run (tm M e).step (cfg (fieldLabel f) (frame q rest) out tok s)
      (cfg (afterField f) (frame q.tail rest) ((fieldBytes f []).reverse ++ out) tok s) 1 := by
  apply Run.one
  rw [front_step]
  rcases h with rfl | ⟨t,rfl⟩ <;> cases f <;>
    simp [fieldLabel,afterField,prog,field,getQ_spec,fieldBytes,put_spec,jump,TM2.stepAux,cfg] <;> rfl

private theorem next_field (f : Bool) (t rest out tok : Word) (s : Store M) :
    Run (tm M e).step (cfg (fieldLabel f) (frame (true::t) rest) out tok s)
      (cfg (fieldLabel f) (frame (t.drop 5) rest)
        ((oneFieldBit f (t[2]?.getD false)).reverse ++ out) tok s) 1 := by
  apply Run.one
  rw [front_step]
  cases f <;>
    simp only [fieldLabel,prog,field,Bool.false_eq_true,if_false,if_true,
      getQ_spec,List.getElem?_cons_zero,List.drop_succ_cons,List.drop_zero]

  all_goals cases hb : t[2]? with
  | none => simp [hb,oneFieldBit,put_spec,getQ_spec,List.drop_drop,jump,TM2.stepAux,cfg]; rfl
  | some b => cases b <;> simp [hb,oneFieldBit,put_spec,getQ_spec,List.drop_drop,jump,TM2.stepAux,cfg] <;> rfl

theorem field_run (f : Bool) (q rest out tok : Word) (s : Store M) :
    Run (tm M e).step (cfg (fieldLabel f) (frame q rest) out tok s)
      (cfg (afterField f) (frame (readField q).2 rest)
        ((fieldBytes f (readField q).1).reverse ++ out) tok s) (q.length+1) := by
  rcases q with _ | ⟨_ | _,t⟩
  · rw [readField]; exact finish_field f [] rest out tok s (Or.inl rfl)
  · rw [readField]
    exact (finish_field f (false::t) rest out tok s (Or.inr ⟨_,rfl⟩)).mono (by simp)
  · rw [readField]
    have step := next_field (e := e) f t rest out tok s
    have tail := field_run f (t.drop 5) rest ((oneFieldBit f (t[2]?.getD false)).reverse ++ out) tok s
    have joined := step.trans tail
    rw [bytes_cons, List.reverse_append, List.append_assoc]
    apply joined.mono
    simp; omega
termination_by q.length
decreasing_by simp

theorem count_run (q rest out : Word) (base : Nat) (s : Store M) :
    Run (tm M e).step (cfg .count (frame q rest) out (List.replicate base true) s)
      (cfg .cert rest out (List.replicate (base + fuelCount q) true) s) (q.length+1) := by
  cases q with
  | nil =>
    apply Run.one
    rw [front_step]
    simp [prog,getQ_spec,skipIn,jump,TM2.stepAux,cfg,fuelCount]; rfl
  | cons b t =>
    have step : Run (tm M e).step (cfg .count (frame (b::t) rest) out (List.replicate base true) s)
        (cfg .count (frame (t.drop 2) rest) out (List.replicate (base+1) true) s) 1 := by
      apply Run.one
      rw [front_step]
      simp [prog,getQ_spec,TM2.stepAux,jump,cfg,List.replicate_succ]; rfl
    have tail := count_run (t.drop 2) rest out (base+1) s
    have hcount : base + 1 + fuelCount (t.drop 2) = base + fuelCount (b::t) := by
      simp [fuelCount]; omega
    rw [hcount] at tail
    apply (step.trans tail).mono
    simp; omega
termination_by q.length
decreasing_by simp

theorem cert_run (t out : Word) (k : Nat) (s : Store M) :
    Run (tm M e).step (cfg .cert (encode t) out (List.replicate k true) s)
      (cfg .clear [] ((encode (t.take k)).reverse ++ out) (List.replicate (k-t.length) true) s)
      (t.length+1) := by
  induction t generalizing out k with
  | nil =>
    apply Run.one
    rw [front_step]
    simp [prog,popIn,jump,TM2.stepAux,cfg,show encode [] = [] from rfl]; rfl
  | cons b t ih =>
    cases k with
    | zero =>
      have step : Run (tm M e).step (cfg .cert (encode (b::t)) out [] s)
          (cfg .cert (encode t) out [] s) 1 := by
        apply Run.one; rw [front_step]
        cases b <;> simp [prog,encode_cons,singleBit,popIn,skipIn,useToken,TM2.stepAux,jump,cfg] <;> rfl
      simpa [encode,Nat.add_comm] using step.trans (ih out 0)
    | succ k =>
      have step : Run (tm M e).step (cfg .cert (encode (b::t)) out (List.replicate (k+1) true) s)
          (cfg .cert (encode t) ((singleBit b).reverse ++ out) (List.replicate k true) s) 1 := by
        apply Run.one; rw [front_step]
        cases b <;> simp [prog,encode_cons,singleBit,popIn,skipIn,useToken,put_spec,TM2.stepAux,
          jump,cfg,List.replicate_succ] <;> rfl
      simpa [encode_cons,List.reverse_append,List.append_assoc,Nat.add_comm,Nat.add_left_comm,
        Nat.add_assoc] using step.trans (ih ((singleBit b).reverse ++ out) k)

theorem clear_run (out : Word) (k : Nat) (s : Store M) :
    Run (tm M e).step (cfg .clear [] out (List.replicate k true) s)
      (cfg .move [] out [] s) (k+1) := by
  induction k with
  | zero =>
    apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg]; rfl
  | succ k ih =>
    have step : Run (tm M e).step (cfg .clear [] out (List.replicate (k+1) true) s)
        (cfg .clear [] out (List.replicate k true) s) 1 := by
      apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg,List.replicate_succ]; rfl
    simpa [Nat.add_comm] using step.trans ih

theorem move_run (out : Word) (s : Store M) :
    Run (tm M e).step (cfg .move [] out [] s)
      (liftCfg ⟨some M.main,M.initialState,
        Function.update s M.k₀ ((out.map e.symm).reverse ++ s M.k₀)⟩) (out.length+1) := by
  induction out generalizing s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front_step]; simp [prog,liftCfg,TM2.stepAux]; rfl
  | cons b out ih =>
    have step : Run (tm M e).step (cfg .move [] (b::out) [] s)
        (cfg .move [] out [] (Function.update s M.k₀ (e.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front_step]; simp [prog,jump,TM2.stepAux,cfg]; rfl
    have joined := step.trans (ih _)
    simp only [Function.update_self,Function.update_idem] at joined
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using joined

end BoundedWitnessReduction.PrefixVerifier.Machine

/- Membership in the pinned NP class of the bounded prefix query language. -/
namespace BoundedWitnessReduction.PrefixVerifier
open Turing Computability ComplexityTheory Machine

private theorem enc_len (a : Word) : (encode a).length = 3*a.length := by
  induction a with
  | nil => rfl
  | cons b a ih => rw [encode_cons,List.length_append,ih]; change 3 + _ = _; simp; omega

private theorem frame_len (a b : Word) : (frame a b).length = 6*a.length + 1 + b.length := by
  simp [frame,BitstringEncoding.length_delimit,enc_len]; omega

private theorem init_eq {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool} (i : Word) :
    initList (tm M e) i = cfg .first i [] [] (fun _ => []) := by
  simp only [initList,cfg]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl

private theorem old_init {M : FinTM2} (a : List (M.Γ M.k₀)) :
    (⟨some M.main,M.initialState,Function.update (fun _ => []) M.k₀ a⟩ : M.Cfg) =
      initList M a := by
  simp only [initList]; congr 1; funext k
  by_cases h : k = M.k₀
  · subst h; simp
  · rw [Function.update_of_ne h,dif_neg h]

private theorem prep_run {M : FinTM2} {e : M.Γ M.k₀ ≃ Bool} (q w : Word) :
    let raw := frame q (encode w)
    let input := prepare (q,w)
    let result := frame input.1 (encode input.2)
    Run (tm M e).step (initList (tm M e) raw) (liftCfg (initList M (result.map e.symm)))
      (20*(raw.length+1)) ∧ result.length ≤ 20*(raw.length+1) := by
  let x := readField q
  let p := readField x.2
  let k := fuelCount p.2
  let result := frame x.1 (encode (p.1 ++ w.take k))
  have a := field_run (e := e) true q (encode w) [] [] (fun _ => [])
  have b := field_run (e := e) false x.2 (encode w) (frame x.1 []).reverse [] (fun _ => [])
  have c := count_run (e := e) p.2 (encode w)
    ((encode p.1).reverse ++ (frame x.1 []).reverse) 0 (fun _ => [])
  have d := cert_run (e := e) w ((encode p.1).reverse ++ (frame x.1 []).reverse) k (fun _ => [])
  have er := clear_run (e := e) result.reverse (k-w.length) (fun _ => [])
  have mv := move_run (e := e) result.reverse (fun _ => [])
  have wire : (encode (w.take k)).reverse ++ ((encode p.1).reverse ++ (frame x.1 []).reverse) =
      result.reverse := by simp [result,frame,encode_append,List.reverse_append,List.append_assoc]
  simp only [fieldLabel,afterField,fieldBytes,if_true,List.append_nil] at a
  simp only [fieldLabel,afterField,fieldBytes,Bool.false_eq_true,if_false] at b
  simp only [Nat.zero_add] at c
  rw [wire] at d
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,old_init] at mv
  have run := ((((a.trans b).trans c).trans d).trans er).trans mv
  have hx : x.1.length + x.2.length ≤ q.length := read_bounds q
  have hp : p.1.length + p.2.length ≤ x.2.length := read_bounds x.2
  have hk : k ≤ p.2.length := by dsimp [k,fuelCount]; omega
  have hr : result.length ≤ 9*q.length + 3*w.length + 1 := by
    simp only [result,frame_len,enc_len,List.length_append,List.length_take]
    omega
  change Run _ (initList _ (frame q (encode w))) (liftCfg (initList M (result.map e.symm))) _ ∧ _
  rw [init_eq]
  constructor
  · apply run.mono
    rw [frame_len q (encode w),enc_len w]; omega
  · change result.length ≤ 20*((frame q (encode w)).length+1)
    rw [frame_len q (encode w),enc_len w]; omega

private theorem poly_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem wrapsVerifier : WrapsVerifier := by
  intro R ⟨m⟩
  let cost : Polynomial Nat := 20*(Polynomial.X+1)
  refine ⟨{
    tm := tm m.tm m.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := m.outputAlphabet
    time := cost + m.time.comp cost
    outputsFun := fun z => ?_ }⟩
  let raw := frame z.1 (encode z.2)
  let data := prepare z
  let prepared := frame data.1 (encode data.2)
  obtain ⟨run,bound⟩ := prep_run (M := m.tm) (e := m.inputAlphabet) z.1 z.2
  have runR := call_verifier (e := m.inputAlphabet) (m.outputsFun data)
  have total := run.trans runR
  have hc : cost.eval raw.length = 20*(raw.length+1) := by simp [cost]
  have hb : m.time.eval prepared.length ≤ m.time.eval (cost.eval raw.length) := by
    apply poly_mono; rw [hc]; exact bound
  have timeBound : 20*(raw.length+1) + m.time.eval prepared.length ≤
      (cost + m.time.comp cost).eval raw.length := by
    rw [Polynomial.eval_add,Polynomial.eval_comp]
    exact Nat.add_le_add (Nat.le_of_eq hc.symm) hb
  change TM2OutputsInTime (tm m.tm m.inputAlphabet) (List.map id raw) _ _
  erw [List.map_id]
  apply Classical.choice
  obtain ⟨t,ht,he⟩ := total.mono timeBound
  exact ⟨⟨⟨t,he⟩,ht⟩⟩

theorem prefixQueriesInNP : PrefixQueriesInNP := prefixQueries_of_wrapper wrapsVerifier

end BoundedWitnessReduction.PrefixVerifier

/- Two independent machine constructions suffice for the remaining runtime
obligation. The loop consumes one input-budget bit per step. -/

namespace BoundedWitnessReduction.Loop
open ComplexityTheory

abbrev Update := Word × Word × Word → Word

def start (oracle : DecisionProblem) (z : Word × Word) : Word :=
  if oracle (queryWord z.1 [] z.2.length) then [true] else []

def next (R : Verifier) (oracle : DecisionProblem) (z : Word × Word × Word) : Word :=
  match z.2.1 with
  | [] => []
  | tag :: p =>
    if R (z.1,p) then tag :: p
    else tag :: (p ++ [!(oracle (queryWord z.1 (p ++ [false]) z.2.2.length))])

def run (update : Update) (x : Word) : Word → Word → Word
  | [], s => s
  | _::fuel, s => run update x fuel (update (x,s,fuel))

theorem start_size (oracle : DecisionProblem) (z : Word × Word) : (start oracle z).length ≤ 1 := by
  unfold start; split <;> decide

theorem next_size (R : Verifier) (oracle : DecisionProblem) (x s fuel : Word) :
    (next R oracle (x,s,fuel)).length ≤ s.length + 1 := by
  cases s with
  | nil => change 0 ≤ 1; decide
  | cons tag p => simp only [next]; split <;> simp

theorem run_size (update : Update) (growth : ∀ x s fuel, (update (x,s,fuel)).length ≤ s.length+1)
    (x fuel s : Word) : (run update x fuel s).length ≤ s.length + fuel.length := by
  induction fuel generalizing s with
  | nil => simp [run]
  | cons b fuel ih =>
    have h := ih (update (x,s,fuel))
    have g := growth x s fuel
    simp only [run,List.length_cons]; omega

private theorem run_failed (R : Verifier) (o : DecisionProblem) (x fuel : Word) :
    run (next R o) x fuel [] = [] := by
  induction fuel with
  | nil => rfl
  | cons b f ih => exact ih

private theorem hit_stays (R : Verifier) (o : DecisionProblem) (x p fuel : Word)
    (h : R (x,p) = true) : run (next R o) x fuel (true::p) = true::p := by
  induction fuel with
  | nil => rfl
  | cons b f ih => simpa only [run,next,h,if_true] using ih

private theorem run_live (R : Verifier) (o : DecisionProblem) (x fuel p : Word) :
    run (next R o) x fuel (true :: p) =
      true :: descend (fun w => R (x,w)) (fun w k => o (queryWord x w k)) fuel.length p := by
  induction fuel generalizing p with
  | nil => rfl
  | cons b fuel ih =>
    by_cases doneHere : R (x,p) = true
    · rw [hit_stays _ _ _ _ _ doneHere]; simp [descend,doneHere]
    · cases h : o (queryWord x (p ++ [false]) fuel.length) <;>
        simp [run,next,descend,doneHere,h,ih]

theorem run_eq_finder (R : Verifier) (o : DecisionProblem) (z : Word × Word) :
    run (next R o) z.1 z.2 (start o z) = finder R o z := by
  cases h : o (queryWord z.1 [] z.2.length) <;>
    simp [start,finder,h,run_failed,run_live]

/-- Polynomial time for building the first state and for one explicit update. -/
def LocalOperations : Prop :=
  ∀ (R : Verifier) (o : DecisionProblem), IsPolyTime R → IsPolyTime o →
    IsPolyTime (start o) ∧ IsPolyTime (next R o)

/-- Closure of polynomial time under a unary-bounded loop with a one-bit
    initial state and at most one bit of state growth per iteration. -/
def UnaryIteration : Prop :=
  ∀ (init : Word × Word → Word) (step : Update), IsPolyTime init → IsPolyTime step →
    (∀ z, (init z).length ≤ 1) →
    (∀ x s fuel, (step (x,s,fuel)).length ≤ s.length+1) →
    IsPolyTime (fun z : Word × Word => run step z.1 z.2 (init z))

theorem finder_time_of_local_and_loop (localOps : LocalOperations) (loop : UnaryIteration) :
    FinderPolyTime := by
  intro R o hr ho
  obtain ⟨ha,hb⟩ := localOps R o hr ho
  simpa only [run_eq_finder] using loop (start o) (next R o) ha hb (start_size o) (next_size R o)

end BoundedWitnessReduction.Loop

namespace BoundedWitnessReduction
open ComplexityTheory
theorem boundedSearch_of_local_and_iteration
    (oneStep : Loop.LocalOperations) (boundedLoop : Loop.UnaryIteration) :
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) :=
  search_of_prefix_and_loop PrefixVerifier.prefixQueriesInNP
    (Loop.finder_time_of_local_and_loop oneStep boundedLoop)
end BoundedWitnessReduction

/-
# Полиномиальное время инициализации и одного шага поиска

Вход шага состоит из исходной строки, текущего состояния и остатка бюджета в унарной
записи. Конечные автоматы готовят запросы для двух полиномиальных подпрограмм.
Машина `Record` сохраняет вход и добавляет к нему бит ответа каждой подпрограммы.
По этим двум битам последний автомат возвращает обновлённое состояние.

Итоговая теорема `BoundedWitnessReduction.Local.localOperations` доказывает обе части
`Loop.LocalOperations` в модели FinTM2 из formal-conjectures.
-/

namespace BoundedWitnessReduction.Local
open Turing ComplexityTheory PrefixVerifier.Machine
abbrev Poly {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

theorem compose {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : B → C} (hf : Poly ea eb f) (hg : Poly eb ec g) : Poly ea ec (g ∘ f) :=
  let ⟨m⟩ := hf; let ⟨n⟩ := hg; ⟨TM2Composition.compComputable m n⟩

def bit (b : Bool) : Word := [b]
def tagged {A : Type} (enc : A → Word) (z : Bool × A) : Word := z.1 :: enc z.2
end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local
open Turing ComplexityTheory PrefixVerifier.Machine

structure Scanner where
  Q : Type
  [finite : Fintype Q]
  initial : Q
  read : Q → Bool → Q × Word
  finish : Q → Word

namespace Scanner
variable (S : Scanner)

def scan : S.Q → Word → Word
  | q, [] => S.finish q
  | q, b::w => (S.read q b).2 ++ scan (S.read q b).1 w

def emit {Q : Type} (bits : Word) (cont : TM2.Stmt (fun _ : Bool => Bool) Q (Option Bool)) :=
  bits.foldr (fun b s => .push true (fun _ => b) s) cont

def prog : Option S.Q → TM2.Stmt (fun _ : Bool => Bool) (Option S.Q) (Option Bool)
  | some q =>
    let go := fun b => emit (S.read q b).2 (.goto fun _ => some (S.read q b).1)
    .pop false (fun _ o => o) <| .branch Option.isSome
      (.branch (fun o => o.getD false) (go true) (go false))
      (emit (S.finish q) (.goto fun _ => none))
  | none => .pop true (fun _ o => o) <| .branch Option.isSome
      (.push false (fun o => o.getD false) (.goto fun _ => none))
      (.load (fun _ => none) .halt)

def tm : FinTM2 :=
  letI := S.finite
  { K := Bool, k₀ := false, k₁ := false, Γ := fun _ => Bool,
    Λ := Option S.Q, main := some S.initial, σ := Option Bool,
    initialState := none, m := S.prog }

def mem (i a : Word) : Bool → Word | false => i | true => a
@[simp] theorem upd_i (i a i' : Word) :
    Function.update (mem i a) false i' = mem i' a := by funext k; cases k <;> simp [mem]
@[simp] theorem upd_a (i a a' : Word) :
    Function.update (mem i a) true a' = mem i a' := by funext k; cases k <;> simp [mem]
@[simp] theorem inp (i a : Word) : mem i a false = i := rfl
@[simp] theorem aux (i a : Word) : mem i a true = a := rfl

def cfg (q : Option S.Q) (o : Option Bool) (i a : Word) : S.tm.Cfg := ⟨some q,o,mem i a⟩

theorem emit_eval {Q : Type} (bits : Word) (cont : TM2.Stmt (fun _ : Bool => Bool) Q (Option Bool))
    (o : Option Bool) (i a : Word) : TM2.stepAux (emit bits cont) o (mem i a) =
      TM2.stepAux cont o (mem i (bits.reverse ++ a)) := by
  induction bits generalizing a with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push true (fun _ => b) (emit t cont)) _ _ = _
    simp [TM2.stepAux,ih,List.reverse_cons,List.append_assoc]

theorem read_run (q : S.Q) (i a : Word) (o : Option Bool) :
    ∃ o', Run S.tm.step (S.cfg (some q) o i a)
      (S.cfg none o' [] ((S.scan q i).reverse ++ a)) (i.length+1) := by
  induction i generalizing q a o with
  | nil =>
    refine ⟨none,Run.one ?_⟩
    change some (TM2.stepAux (S.prog (some q)) o (mem [] a)) = _
    simp [prog,TM2.stepAux,emit_eval,scan,cfg]; rfl
  | cons b t ih =>
    have step : Run S.tm.step (S.cfg (some q) o (b::t) a)
        (S.cfg (some (S.read q b).1) (some b) t ((S.read q b).2.reverse ++ a)) 1 := by
      apply Run.one
      change some (TM2.stepAux (S.prog (some q)) o (mem (b::t) a)) = _
      cases b <;> simp [prog,TM2.stepAux,emit_eval,cfg] <;> rfl
    obtain ⟨o',rest⟩ := ih (S.read q b).1 ((S.read q b).2.reverse ++ a) (some b)
    exact ⟨o',by simpa [scan,List.reverse_append,List.append_assoc,Nat.add_comm] using step.trans rest⟩

theorem reverse_run (a i : Word) (o : Option Bool) :
    Run S.tm.step (S.cfg none o i a) (haltList S.tm (a.reverse ++ i)) (a.length+1) := by
  induction a generalizing i o with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (S.prog none) o (mem i [])) = _
    simp [prog,TM2.stepAux]
    congr 2; funext k; cases k <;> rfl
  | cons b t ih =>
    have step : Run S.tm.step (S.cfg none o i (b::t)) (S.cfg none (some b) (b::i) t) 1 := by
      apply Run.one
      change some (TM2.stepAux (S.prog none) o (mem i (b::t))) = _
      simp [prog,TM2.stepAux,cfg]; rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using step.trans (ih (b::i) (some b))

theorem polynomial {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (correct : ∀ x, S.scan S.initial (ea x) = eb (f x)) : Poly ea eb f := by
  classical
  let _ := S.finite
  let lengths (q : S.Q) := (S.finish q).length + (S.read q true).2.length + (S.read q false).2.length
  let K := Finset.univ.sup lengths
  have atQ (q : S.Q) : lengths q ≤ K := Finset.le_sup (f := lengths) (Finset.mem_univ q)
  have length_bound (q : S.Q) (w : Word) : (S.scan q w).length ≤ (w.length+1)*K := by
    induction w generalizing q with
    | nil =>
      have h := atQ q
      simp only [lengths] at h; simpa [scan] using (show (S.finish q).length ≤ K by omega)
    | cons b t ih =>
      have h := atQ q
      have h' := ih (S.read q b).1
      have hb : (S.read q b).2.length ≤ K := by cases b <;> dsimp [lengths] at h <;> omega
      simp only [scan,List.length_append,List.length_cons]
      rw [Nat.succ_mul (t.length+1) K]; omega
  refine ⟨{
    tm := S.tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2 + (Polynomial.X+1)*Polynomial.C K
    outputsFun := fun x => ?_ }⟩
  have init : initList S.tm (ea x) = S.cfg (some S.initial) none (ea x) [] := by
    simp only [initList,cfg]; congr 1; funext k; cases k <;> rfl
  apply Classical.choice
  obtain ⟨o,h₁⟩ := S.read_run S.initial (ea x) [] none
  simp only [List.append_nil] at h₁
  have h₂ := S.reverse_run (S.scan S.initial (ea x)).reverse [] o
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have run := h₁.trans h₂
  rw [← init,correct] at run
  have bound := length_bound S.initial (ea x)
  rw [correct] at bound
  change Nonempty (TM2OutputsInTime S.tm (List.map id (ea x)) (some (List.map id (eb (f x)))) _)
  erw [List.map_id,List.map_id]
  obtain ⟨t,ht,he⟩ := run
  exact ⟨⟨⟨t,he⟩,by simp; omega⟩⟩

end Scanner
end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local.Record
open Turing ComplexityTheory PrefixVerifier.Machine

variable (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

-- Run a Boolean subroutine with a saved copy of its input. Its halt becomes
-- a return to the short instruction that prefixes the answer to the copy.
def call : TM2.Stmt M.Γ M.Λ M.σ → Stmt M
  | .push k f q => .push (.inr k) (fun v => f v.1) (call q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o,v.2)) (call q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o,v.2)) (call q)
  | .load f q => .load (fun v => (f v.1,v.2)) (call q)
  | .branch f p q => .branch (fun v => f v.1) (call p) (call q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto fun _ => .inr .cert

def program : M.Λ ⊕ Phase → Stmt M
  | .inl l => call M (M.m l)
  | .inr .first => .pop (.inl .inp) (fun v o => (v.1,o)) <| .branch (·.2.isSome)
      (.push (.inl .rev) (fun v => v.2.getD false) (jump M .first)) (jump M .second)
  | .inr .second => .pop (.inl .rev) (fun v o => (v.1,o)) <| .branch (·.2.isSome)
      (.push (.inl .inp) (fun v => v.2.getD false)
        (.push (.inr M.k₀) (fun v => ei.symm (v.2.getD false)) (jump M .second)))
      (.load (fun v => (v.1,none)) (.goto fun _ => .inl M.main))
  | .inr _ => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo)) <|
      .push (.inl .inp) (fun v => v.2.getD false) (.load (fun _ => (M.initialState,none)) .halt)

def machine : FinTM2 :=
  { PrefixVerifier.Machine.tm M ei with k₁ := .inl .inp, m := program M ei eo }

variable {M ei eo}
def pre (p : Phase) (i a : Word) (s : Store M) : (machine M ei eo).Cfg :=
  ⟨some (.inr p),(M.initialState,none),mem M i a [] s⟩

def embed (input : Word) (c : M.Cfg) : (machine M ei eo).Cfg :=
  ⟨some (c.l.elim (.inr .cert) Sum.inl),(c.var,none),mem M input [] [] c.stk⟩

theorem call_aux (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Store M) (w : Word) :
    TM2.stepAux (call M q) (v,none) (mem M w [] [] s) =
      embed (ei := ei) (eo := eo) w (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push _ _ _ ih | pop _ _ _ ih => simp only [call,TM2.stepAux,upd_old]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [call,TM2.stepAux]; exact ih _ _
  | branch f _ _ h₁ h₂ => simp only [call,TM2.stepAux,h₁,h₂]; cases f v <;> rfl
  | goto | halt => rfl

theorem call_step (w : Word) (a b : M.Cfg) (h : M.step a = some b) :
    (machine M ei eo).step (embed w a) = some (embed w b) := by
  rcases a with ⟨_ | l,v,s⟩
  · cases h
  · change some (TM2.stepAux (M.m l) v s) = some b at h
    cases h
    change some (TM2.stepAux (call M (M.m l)) (v,none) (mem M w [] [] s)) = _
    rw [call_aux (ei := ei) (eo := eo)]
    rfl

theorem front (p : Phase) (i a : Word) (s : Store M) :
    (machine M ei eo).step (pre p i a s) =
      some (TM2.stepAux (program M ei eo (.inr p)) (M.initialState,none) (mem M i a [] s)) := rfl

theorem copy_run (w a : Word) (s : Store M) :
    Run (machine M ei eo).step (pre .first w a s) (pre .second [] (w.reverse ++ a) s)
      (w.length+1) := by
  induction w generalizing a with
  | nil => apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
  | cons b w ih =>
    have step : Run (machine M ei eo).step (pre .first (b::w) a s) (pre .first w (b::a) s) 1 := by
      apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using step.trans (ih (b::a))

theorem restore_run (a i : Word) (s : Store M) :
    Run (machine M ei eo).step (pre .second i a s)
      (embed (a.reverse ++ i) ⟨some M.main,M.initialState,
        Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀)⟩) (a.length+1) := by
  induction a generalizing i s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,TM2.stepAux,embed]; rfl
  | cons b a ih =>
    have step : Run (machine M ei eo).step (pre .second i (b::a) s)
        (pre .second (b::i) a (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,jump,TM2.stepAux,pre]; rfl
    have h := step.trans (ih (b::i) _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

private theorem cleaned (w : Word) :
    (⟨none,(M.initialState,none),mem M w [] [] (fun _ => [])⟩ : (machine M ei eo).Cfg) =
      haltList (machine M ei eo) w := by
  simp only [haltList]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl

theorem answer (w : Word) (b : Bool) :
    Run (machine M ei eo).step (embed w (haltList M [eo.symm b]))
      (haltList (machine M ei eo) (b::w)) 1 := by
  have hs : (haltList M [eo.symm b]).stk =
      Function.update (fun k => ([] : List (M.Γ k))) M.k₁ [eo.symm b] := by
    funext k; by_cases h : k = M.k₁
    · subst k; simp [haltList]
    · simp [haltList,h,Function.update_of_ne]
  apply Run.one
  change some (TM2.stepAux (program M ei eo (.inr .cert)) (M.initialState,none)
    (mem M w [] [] (haltList M [eo.symm b]).stk)) = _
  rw [hs]
  have goalEnd := cleaned (M := M) (ei := ei) (eo := eo) (b::w)
  apply congrArg some
  refine Eq.trans ?_ goalEnd
  simp [program,TM2.stepAux]
  rfl

theorem polynomial {A : Type} {ea : A → Word} {f : A → Bool} (poly : Poly ea bit f) :
    Poly ea (tagged ea) (fun x => (f x,x)) := by
  obtain ⟨m⟩ := poly
  refine ⟨{
    tm := machine m.tm m.inputAlphabet m.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2*Polynomial.X + 3 + m.time
    outputsFun := fun x => ?_ }⟩
  let w := ea x
  have hinit : initList (machine m.tm m.inputAlphabet m.outputAlphabet) w =
      pre .first w [] (fun _ => []) := by
    simp only [initList,pre]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have ho : (⟨some m.tm.main,m.tm.initialState,
      Function.update (fun _ => []) m.tm.k₀ (w.map m.inputAlphabet.symm)⟩ : m.tm.Cfg) =
      initList m.tm (w.map m.inputAlphabet.symm) := by
    simp only [initList]; congr 1; funext k; by_cases h : k = m.tm.k₀
    · subst k; simp
    · rw [Function.update_of_ne h,dif_neg h]
  have cp := copy_run (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w [] (fun _ => [])
  have rs := restore_run (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w.reverse [] (fun _ => [])
  simp only [List.append_nil,List.reverse_reverse,List.map_reverse,List.length_reverse] at cp rs
  rw [ho] at rs
  obtain ⟨⟨n,hn⟩,ht⟩ := m.outputsFun x
  have sim := TM2Composition.iter_sim (embed (ei := m.inputAlphabet) (eo := m.outputAlphabet) w)
    (call_step w) _ _ _ hn
  have rc : Run (machine m.tm m.inputAlphabet m.outputAlphabet).step
      (embed w (initList m.tm (w.map m.inputAlphabet.symm)))
      (embed w (haltList m.tm [m.outputAlphabet.symm (f x)])) (m.time.eval w.length) :=
    ⟨n,ht,sim⟩
  have run := ((cp.trans rs).trans rc).trans (answer w (f x))
  rw [← hinit] at run
  change TM2OutputsInTime (machine m.tm m.inputAlphabet m.outputAlphabet)
    (List.map id w) (some (List.map id (f x :: w))) _
  erw [List.map_id,List.map_id]
  apply Classical.choice
  obtain ⟨t,ht',he⟩ := run
  exact ⟨⟨⟨t,he⟩,by change t ≤ (2*Polynomial.X + 3 + m.time).eval w.length; simp; omega⟩⟩

end BoundedWitnessReduction.Local.Record

namespace BoundedWitnessReduction.Local
open PrefixVerifier

structure Rule where
  first : Bool → Word
  more : Bool → Word
  close : Bool → Word

def Rule.chunk (r : Rule) (seen b : Bool) := if seen then r.more b else r.first b

def Rule.render (r : Rule) : Bool → Word → Word
  | seen, [] => r.close seen
  | seen, b::t => r.chunk seen b ++ r.render true t

-- A terminal list consists of three bits per source bit.
def terminal (r : Rule) : Scanner where
  Q := Bool × Fin 3
  initial := (false,0)
  read := fun (seen,k) b => match k with
    | 0 => ((seen,1),[])
    | 1 => ((true,2),r.chunk seen b)
    | _ => ((seen,0),[])
  finish := fun q => r.close q.1

theorem terminal_run (r : Rule) (s : Word) (seen : Bool) :
    (terminal r).scan (seen,0) (encode s) = r.render seen s := by
  induction s generalizing seen with
  | nil => rfl
  | cons b t ih =>
    change [] ++ (r.chunk seen b ++ ([] ++ (terminal r).scan (true,0) (encode t))) = _
    simp [Rule.render,ih]

-- A nonterminal list uses six-bit slots followed by one separator.
def field (r : Rule) (rest : Scanner) : Scanner :=
  letI := rest.finite
  { Q := (Bool × Fin 6) ⊕ rest.Q
    initial := .inl (false,0)
    read := fun s b => match s with
      | .inr q => (.inr (rest.read q b).1,(rest.read q b).2)
      | .inl (seen,k) => match k with
        | 0 => if b then (.inl (seen,1),[]) else (.inr rest.initial,r.close seen)
        | 1 => (.inl (seen,2),[])
        | 2 => (.inl (seen,3),[])
        | 3 => (.inl (true,4),r.chunk seen b)
        | 4 => (.inl (seen,5),[])
        | _ => (.inl (seen,0),[])
    finish := fun s => match s with | .inr q => rest.finish q | .inl _ => [] }

private theorem field_rest (r : Rule) (rest : Scanner) (q : rest.Q) (w : Word) :
    (field r rest).scan (.inr q) w = rest.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b t ih =>
    exact congrArg ((rest.read q b).2 ++ ·) (ih (rest.read q b).1)

theorem field_run (r : Rule) (rest : Scanner) (s w : Word) (seen : Bool) :
    (field r rest).scan (.inl (seen,0)) (frame s w) =
      r.render seen s ++ rest.scan rest.initial w := by
  induction s generalizing seen with
  | nil => exact congrArg (r.close seen ++ ·) (field_rest r rest rest.initial w)
  | cons b t ih =>
    change [] ++ ([] ++ ([] ++ (r.chunk seen b ++ ([] ++ ([] ++
      (field r rest).scan (.inl (true,0)) (frame t w)))))) = _
    simp [ih,Rule.render,List.append_assoc]

-- Read one saved answer before parsing the rest of the input.
def branch (yes no : Scanner) : Scanner :=
  letI := yes.finite; letI := no.finite
  { Q := Option (yes.Q ⊕ no.Q)
    initial := none
    read := fun s b => match s with
      | none => if b then (some (.inl yes.initial),[]) else (some (.inr no.initial),[])
      | some (.inl q) => (some (.inl (yes.read q b).1),(yes.read q b).2)
      | some (.inr q) => (some (.inr (no.read q b).1),(no.read q b).2)
    finish := fun s => match s with
      | none => [] | some (.inl q) => yes.finish q | some (.inr q) => no.finish q }

private theorem branch_yes (yes no : Scanner) (q : yes.Q) (w : Word) :
    (branch yes no).scan (some (.inl q)) w = yes.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact congrArg ((yes.read q b).2 ++ ·) (ih _)

private theorem branch_no (yes no : Scanner) (q : no.Q) (w : Word) :
    (branch yes no).scan (some (.inr q)) w = no.scan q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact congrArg ((no.read q b).2 ++ ·) (ih _)

def Scanner.output (s : Scanner) := s.scan s.initial

theorem branch_run (yes no : Scanner) (b : Bool) (w : Word) :
    (branch yes no).output (b::w) = (if b then yes else no).output w := by
  cases b
  · exact branch_no yes no no.initial w
  · exact branch_yes yes no yes.initial w

theorem field_output (r : Rule) (rest : Scanner) (s w : Word) :
    (field r rest).output (frame s w) = r.render false s ++ rest.output w :=
  field_run r rest s w false

theorem terminal_output (r : Rule) (s : Word) :
    (terminal r).output (encode s) = r.render false s := terminal_run r s false

end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction.Local
open ComplexityTheory PrefixVerifier

private def uniform (f : Bool → Word) (close : Bool → Word) : Rule := ⟨f,f,close⟩
private def allBits (f : Bool → Word) (endBits : Word) : Rule := uniform f (fun _ => endBits)
private def skipFirst (f : Bool → Word) (endBits : Word) : Rule := ⟨fun _ => [],f,fun _ => endBits⟩

private theorem seen_render (r : Rule) (s : Word) :
    r.render true s = s.flatMap r.more ++ r.close true := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [Rule.render,Rule.chunk,ih,List.append_assoc]

private theorem all_render (f : Bool → Word) (endBits s : Word) :
    (allBits f endBits).render false s = s.flatMap f ++ endBits := by
  cases s with
  | nil => rfl
  | cons b t => simp [Rule.render,Rule.chunk,seen_render,allBits,uniform,List.append_assoc]

private theorem skip_render (f : Bool → Word) (endBits s : Word) :
    (skipFirst f endBits).render false s = s.tail.flatMap f ++ endBits := by
  cases s with
  | nil => rfl
  | cons b t => simp [Rule.render,Rule.chunk,seen_render,skipFirst]

private theorem single_blocks (s : Word) : s.flatMap singleBit = encode s := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [encode_cons,ih]

private theorem frame_blocks (s rest : Word) :
    frame s rest = s.flatMap fieldBit ++ false :: rest := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [frame_cons,ih,List.append_assoc]

private theorem zero_blocks (s : Word) :
    s.flatMap (fun _ => singleBit false) = encode (List.replicate s.length false) := by
  induction s with
  | nil => rfl
  | cons b t ih => simp [List.replicate_succ,encode_cons,ih]

private def rawEncoder : Scanner where
  Q := Unit
  initial := ()
  read := fun _ b => ((),singleBit b)
  finish := fun _ => []

private theorem rawEncoder_correct (w : Word) : rawEncoder.output w = encode w := by
  induction w with
  | nil => rfl
  | cons b t ih => exact congrArg (singleBit b ++ ·) ih

private theorem rawEncode : Poly (id : Word → Word) encode id :=
  rawEncoder.polynomial rawEncoder_correct

abbrev PairInput := Word × Word
abbrev StepInput := Word × Word × Word

private def pairEncoding (z : PairInput) := frame z.1 (encode z.2)
private def stepEncoding (z : StepInput) := frame z.1 (frame z.2.1 (encode z.2.2))
private def initialQuery (z : PairInput) := queryWord z.1 [] z.2.length
private def verifierArg (z : StepInput) : PairInput := (z.1,z.2.1.tail)
private def nextQuery (z : StepInput) := queryWord z.1 (z.2.1.tail ++ [false]) z.2.2.length

private def discard := allBits (fun _ => []) []
private theorem discard_render (s : Word) : discard.render false s = [] := by
  rw [discard,all_render]
  induction s with
  | nil => rfl
  | cons b t ih => exact ih

private def fuelRule := allBits (fun _ => singleBit false) []
private def startPrep := field (allBits fieldBit [false,false]) (terminal fuelRule)
private def verifyPrep := field (allBits fieldBit [false])
  (field (skipFirst singleBit []) (terminal discard))
private def queryPrep := field (allBits fieldBit [false])
  (field (skipFirst fieldBit (fieldBit false ++ [false])) (terminal fuelRule))

private theorem startPrep_correct (z : PairInput) : startPrep.output (pairEncoding z) = initialQuery z := by
  rcases z with ⟨x,fuel⟩
  change startPrep.output (frame x (encode fuel)) = frame x (frame [] (encode (List.replicate fuel.length false)))
  rw [startPrep,field_output,terminal_output]
  simp [all_render,fuelRule,zero_blocks,frame_blocks,List.append_assoc]

private theorem verifyPrep_correct (z : StepInput) :
    verifyPrep.output (stepEncoding z) = pairEncoding (verifierArg z) := by
  rcases z with ⟨x,s,fuel⟩
  change verifyPrep.output (frame x (frame s (encode fuel))) = frame x (encode s.tail)
  rw [verifyPrep,field_output,field_output,terminal_output]
  simp [all_render,skip_render,discard,single_blocks,frame_blocks,List.append_assoc]

private theorem queryPrep_correct (z : StepInput) : queryPrep.output (stepEncoding z) = nextQuery z := by
  rcases z with ⟨x,s,fuel⟩
  change queryPrep.output (frame x (frame s (encode fuel))) =
    frame x (frame (s.tail ++ [false]) (encode (List.replicate fuel.length false)))
  rw [queryPrep,field_output,field_output,terminal_output]
  simp [all_render,skip_render,fuelRule,zero_blocks,frame_blocks,List.append_assoc]

private def updateWith (oAnswer rAnswer : Bool) (s : Word) : Word :=
  match s with
  | [] => []
  | tag :: p => if rAnswer then tag :: p else tag :: (p ++ [!oAnswer])

private def leaf (oAnswer rAnswer : Bool) : Scanner := field discard
  (field (uniform singleBit (fun seen => if seen && !rAnswer then singleBit (!oAnswer) else []))
    (terminal discard))

private theorem leaf_correct (oAnswer rAnswer : Bool) (z : StepInput) :
    (leaf oAnswer rAnswer).output (stepEncoding z) = encode (updateWith oAnswer rAnswer z.2.1) := by
  rcases z with ⟨x,s,fuel⟩
  change (leaf oAnswer rAnswer).output (frame x (frame s (encode fuel))) = encode (updateWith oAnswer rAnswer s)
  rw [leaf,field_output,field_output,terminal_output]
  cases s with
  | nil => simp only [discard_render,List.nil_append,Rule.render,uniform,updateWith]; rfl
  | cons tag p =>
    cases rAnswer <;>
      simp [discard_render,Rule.render,Rule.chunk,uniform,seen_render,single_blocks,updateWith,
        encode_cons,encode_append]
    rfl

private def chooseUpdate := branch (branch (leaf true true) (leaf true false))
  (branch (leaf false true) (leaf false false))

private theorem finishUpdate : Poly (tagged (tagged stepEncoding)) encode
    (fun z => updateWith z.1 z.2.1 z.2.2.2.1) := by
  apply chooseUpdate.polynomial
  rintro ⟨o,r,z⟩
  change chooseUpdate.output (o :: r :: stepEncoding z) = encode (updateWith o r z.2.1)
  cases o <;> cases r <;> simp only [chooseUpdate,branch_run,if_true,if_false,Bool.false_eq_true,
    leaf_correct]

private def startFrom (b : Bool) : Word := if b then [true] else []
private theorem finishStart : Poly bit encode startFrom := by
  apply (branch (terminal (allBits (fun _ => []) (encode [true])))
    (terminal discard)).polynomial
  intro b
  cases b <;> rfl

theorem localOperations : Loop.LocalOperations := by
  intro R o hr ho
  have firstQuery : Poly pairEncoding id initialQuery := startPrep.polynomial startPrep_correct
  have verify : Poly stepEncoding pairEncoding verifierArg := verifyPrep.polynomial verifyPrep_correct
  have probe : Poly (tagged stepEncoding) id (fun z => nextQuery z.2) := by
    apply (branch queryPrep queryPrep).polynomial
    rintro ⟨b,z⟩
    change (branch queryPrep queryPrep).output (b :: stepEncoding z) = nextQuery z
    rw [branch_run,ite_self,queryPrep_correct]
  have oraclePoly : Poly encode bit o := ho
  have verifierPoly : Poly pairEncoding bit R := hr
  constructor
  · exact compose (compose (compose firstQuery rawEncode) oraclePoly) finishStart
  · have storeVerifier := Record.polynomial (compose verify verifierPoly)
    have storeOracle := Record.polynomial (compose (compose probe rawEncode) oraclePoly)
    have combined := compose (compose storeVerifier storeOracle) finishUpdate
    have equiv : (fun z : StepInput => updateWith (o (nextQuery z)) (R (verifierArg z)) z.2.1) =
        Loop.next R o := by
      funext ⟨x,s,fuel⟩
      cases s <;> rfl
    rw [← equiv]
    exact combined

end BoundedWitnessReduction.Local

namespace BoundedWitnessReduction

theorem finder_time_of_iteration (boundedLoop : Loop.UnaryIteration) : FinderPolyTime :=
  Loop.finder_time_of_local_and_loop Local.localOperations boundedLoop

end BoundedWitnessReduction

/-
# Полиномиальное время поиска с унарным бюджетом

Один вызов машины возвращает бит продолжения и закодированный результат. При продолжении
управляющая машина переносит результат на вход и запускает тот же код ещё раз.
При остановке она возвращает текущее состояние. Индукция по остатку бюджета даёт
общую оценку времени в `Iteration.fullRun`.

Теорема `BoundedWitnessReduction.Iteration.unaryIteration` замыкает вторую лемму.
`BoundedWitnessReduction.boundedWitnessSearch` объединяет её с первой леммой и
с верификатором префиксных запросов. Её формулировка совпадает с H1 из PR #145016.
-/

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier.Machine Local

inductive Mode | retain | iterate

abbrev Config (M : FinTM2) := TM2.Cfg (Γ M) (M.Λ ⊕ Phase) (M.σ × Option Bool)
variable (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

def halt : Stmt M := .load (fun _ => (M.initialState,none)) .halt
def restart : Stmt M := .load (fun _ => (M.initialState,none)) (.goto fun _ => .inl M.main)

/-- On return, either save the output before the original input or read a continuation bit.
The restart path drains and reloads the embedded machine even when its input and output
stacks coincide. -/
def program (mode : Mode) : M.Λ ⊕ Phase → Stmt M
  | .inl l => Record.call M (M.m l)
  | .inr .first => Record.program M ei eo (.inr .first)
  | .inr .second => Record.program M ei eo (.inr .second)
  | .inr .cert => match mode with
    | .retain => .push (.inl .inp) (fun _ => false) (jump M .count)
    | .iterate => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo))
        (.branch (fun v => v.2.getD false) (jump M .count) (halt M))
  | .inr .count => .pop (.inr M.k₁) (fun v o => (v.1,o.map eo)) <|
      .branch (·.2.isSome) (.push (.inl .rev) (fun v => v.2.getD false) (jump M .count))
        (jump M .move)
  | .inr _ => .pop (.inl .rev) (fun v o => (v.1,o)) <| match mode with
    | .retain => .branch (·.2.isSome)
        (.push (.inl .inp) (fun v => v.2.getD false) (.push (.inl .inp) (fun _ => true) (jump M .move)))
        (halt M)
    | .iterate => .branch (·.2.isSome)
        (.push (.inr M.k₀) (fun v => ei.symm (v.2.getD false)) (jump M .move)) (restart M)

abbrev transition (mode : Mode) := TM2.step (program M ei eo mode)

def retaining : FinTM2 :=
  { Record.machine M ei eo with m := program M ei eo .retain }

def repeating : FinTM2 :=
  { PrefixVerifier.Machine.tm M ei with
    k₀ := .inr M.k₀
    main := .inl M.main
    Γk₀Fin := M.Γk₀Fin
    m := program M ei eo .iterate }

def empty : Store M := fun _ => []
def input (bs : Word) : Store M := Function.update (empty M) M.k₀ (bs.map ei.symm)
def output (bs : Word) : Store M := Function.update (empty M) M.k₁ (bs.map eo.symm)
def phase (p : Phase) (i a : Word) (s : Store M) : Config M :=
  ⟨some (.inr p),(M.initialState,none),mem M i a [] s⟩
def during (saved : Word) (c : M.Cfg) : Config M :=
  ⟨some (c.l.elim (.inr .cert) Sum.inl),(c.var,none),mem M saved [] [] c.stk⟩
def entry (saved data : Word) : Config M :=
  ⟨some (.inl M.main),(M.initialState,none),mem M saved [] [] (input M ei data)⟩
def stopped (i : Word) (s : Store M) : Config M :=
  ⟨none,(M.initialState,none),mem M i [] [] s⟩

variable {M ei eo}
theorem front (m : Mode) (p : Phase) (i a : Word) (s : Store M) :
    transition M ei eo m (phase M p i a s) =
      some (TM2.stepAux (program M ei eo m (.inr p)) (M.initialState,none) (mem M i a [] s)) := rfl

theorem simulate (mode : Mode) (w : Word) (a b : M.Cfg) (h : M.step a = some b) :
    transition M ei eo mode (during M w a) = some (during M w b) := by
  rcases a with ⟨_ | l,v,s⟩
  · cases h
  · change some (TM2.stepAux (M.m l) v s) = some b at h
    cases h
    exact congrArg some (Record.call_aux (ei := ei) (eo := eo) (M.m l) v s w)

theorem output_eq (bs : Word) : output M eo bs = (haltList M (bs.map eo.symm)).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [output,haltList]
  · simp [output,empty,haltList,h,Function.update_of_ne]

theorem invoke {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (m : TM2ComputableInPolyTime ea eb f) (mode : Mode) (saved : Word) (x : A) :
    Run (transition m.tm m.inputAlphabet m.outputAlphabet mode)
      (entry m.tm m.inputAlphabet saved (ea x))
      (phase m.tm .cert saved [] (output m.tm m.outputAlphabet (eb (f x)))) (m.time.eval (ea x).length) := by
  obtain ⟨⟨n,hn⟩,ht⟩ := m.outputsFun x
  have h := TM2Composition.iter_sim (during m.tm saved)
    (simulate (ei := m.inputAlphabet) (eo := m.outputAlphabet) mode saved) _ _ _ hn
  refine ⟨n,ht,?_⟩
  have hi : input m.tm m.inputAlphabet (ea x) = (initList m.tm ((ea x).map m.inputAlphabet.symm)).stk :=
    TM2Composition.update_nil_eq_initList _ _
  simp only [entry,hi,output_eq]
  exact h

theorem drain (mode : Mode) (i bs a : Word) :
    Run (transition M ei eo mode) (phase M .count i a (output M eo bs))
      (phase M .move i (bs.reverse ++ a) (empty M)) (bs.length+1) := by
  induction bs generalizing a with
  | nil =>
    apply Run.one; rw [front]
    have clear : Function.update (empty M) M.k₁ [] = empty M :=
      Function.update_eq_self M.k₁ (empty M)
    have blank : empty M M.k₁ = [] := rfl
    simp [program,TM2.stepAux,output,jump,phase,clear,blank]
  | cons b t ih =>
    have one : Run (transition M ei eo mode) (phase M .count i a (output M eo (b::t)))
        (phase M .count i (b::a) (output M eo t)) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,output,jump,phase]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using one.trans (ih (b::a))

def payload (w : Word) := w.flatMap (fun b => [true,b])
theorem delimit_payload (w : Word) : BitstringEncoding.delimit w = payload w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [BitstringEncoding.delimit,ih,payload]

theorem packBack (a i : Word) :
    Run (transition M ei eo .retain) (phase M .move i a (empty M))
      (stopped M (payload a.reverse ++ i) (empty M)) (a.length+1) := by
  induction a generalizing i with
  | nil => apply Run.one; rw [front]; simp [program,TM2.stepAux,halt,stopped,payload]
  | cons b t ih =>
    have one : Run (transition M ei eo .retain) (phase M .move i (b::t) (empty M))
        (phase M .move (true::b::i) t (empty M)) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
    simpa [List.reverse_cons,payload,List.append_assoc,Nat.add_comm] using one.trans (ih (true::b::i))

theorem reload (a : Word) (s : Store M) :
    Run (transition M ei eo .iterate) (phase M .move [] a s)
      (⟨some (.inl M.main),(M.initialState,none),mem M [] [] []
        (Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀))⟩ : Config M) (a.length+1) := by
  induction a generalizing s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,restart,TM2.stepAux]
  | cons b t ih =>
    have one : Run (transition M ei eo .iterate) (phase M .move [] (b::t) s)
        (phase M .move [] t (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
    have h := one.trans (ih _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

theorem again (bs : Word) : Run (transition M ei eo .iterate)
    (phase M .cert [] [] (output M eo (true::bs))) (entry M ei [] bs) (2*bs.length+3) := by
  have one : Run (transition M ei eo .iterate) (phase M .cert [] [] (output M eo (true::bs)))
      (phase M .count [] [] (output M eo bs)) 1 := by
    apply Run.one; rw [front]; simp [program,TM2.stepAux,output,phase,jump]
  have h := (one.trans (drain .iterate [] bs [])).trans
    (by simpa only [List.append_nil] using (reload (ei := ei) (eo := eo) bs.reverse (empty M)))
  simpa [entry,input,empty,List.map_reverse,Nat.mul_add,Nat.two_mul,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using h

theorem finish (bs : Word) : Run (transition M ei eo .iterate)
    (phase M .cert [] [] (output M eo (false::bs))) (stopped M [] (output M eo bs)) 1 := by
  apply Run.one; rw [front]; simp [program,TM2.stepAux,output,halt,stopped]

theorem pack (w bs : Word) : Run (transition M ei eo .retain)
    (phase M .cert w [] (output M eo bs)) (stopped M (BitstringEncoding.delimit bs ++ w) (empty M))
    (2*bs.length+3) := by
  have one : Run (transition M ei eo .retain) (phase M .cert w [] (output M eo bs))
      (phase M .count (false::w) [] (output M eo bs)) 1 := by
    apply Run.one; rw [front]; simp [program,TM2.stepAux,jump,phase]
  have h := (one.trans (drain .retain (false::w) bs [])).trans
    (by simpa only [List.append_nil] using (packBack (M := M) (ei := ei) (eo := eo) bs.reverse (false::w)))
  simpa [delimit_payload,List.append_assoc,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier.Machine Local

variable {M : FinTM2} {ei : M.Γ M.k₀ ≃ Bool} {eo : M.Γ M.k₁ ≃ Bool}

private theorem copyInput (w a : Word) (s : Store M) :
    Run (transition M ei eo .retain) (phase M .first w a s)
      (phase M .second [] (w.reverse ++ a) s) (w.length+1) := by
  induction w generalizing a with
  | nil => apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
  | cons b w ih =>
    have one : Run (transition M ei eo .retain) (phase M .first (b::w) a s)
        (phase M .first w (b::a) s) 1 := by
      apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using one.trans (ih (b::a))

private theorem restoreCopies (a i : Word) (s : Store M) :
    Run (transition M ei eo .retain) (phase M .second i a s)
      (⟨some (.inl M.main),(M.initialState,none),mem M (a.reverse ++ i) [] []
        (Function.update s M.k₀ ((a.map ei.symm).reverse ++ s M.k₀))⟩ : Config M) (a.length+1) := by
  induction a generalizing i s with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,Function.update_eq_self]
    apply Run.one; rw [front]; simp [program,Record.program,TM2.stepAux]
  | cons b t ih =>
    have one : Run (transition M ei eo .retain) (phase M .second i (b::t) s)
        (phase M .second (b::i) t (Function.update s M.k₀ (ei.symm b :: s M.k₀))) 1 := by
      apply Run.one; rw [front]; simp [program,Record.program,jump,TM2.stepAux,phase]
    have h := one.trans (ih (b::i) _)
    simp only [Function.update_self,Function.update_idem] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm] using h

private theorem prepareSaved (w : Word) : Run (transition M ei eo .retain)
    (phase M .first w [] (empty M)) (entry M ei w w) (2*w.length+2) := by
  have cp := copyInput (ei := ei) (eo := eo) w [] (empty M)
  have rs := restoreCopies (ei := ei) (eo := eo) w.reverse [] (empty M)
  simp only [List.append_nil,List.reverse_reverse,List.map_reverse,List.length_reverse] at cp rs
  simpa [entry,input,empty,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cp.trans rs

def savedEncoding {A B : Type} (ea : A → Word) (eb : B → Word) (z : B × A) :=
  BitstringEncoding.delimit (eb z.1) ++ ea z.2

/-- Pair the computed word with the original input using a self-delimited first field. -/
theorem retain {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B} (hf : Poly ea eb f) :
    Poly ea (savedEncoding ea eb) (fun x => (f x,x)) := by
  obtain ⟨m⟩ := hf
  let machine := retaining m.tm m.inputAlphabet m.outputAlphabet
  let time := 2*Polynomial.X + 5 + m.time + 2*TM2Composition.midPoly m
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := time, outputsFun := fun x => ?_ }⟩
  let w := ea x
  let result := eb (f x)
  have hi : initList machine w = phase m.tm .first w [] (empty m.tm) := by
    simp only [initList,phase]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have he : haltList machine (BitstringEncoding.delimit result ++ w) =
      stopped m.tm (BitstringEncoding.delimit result ++ w) (empty m.tm) := by
    simp only [haltList,stopped]; congr 1; funext k; rcases k with (_|_|_) | k <;> rfl
  have run := ((prepareSaved (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) w).trans
    (invoke m .retain w x)).trans (pack w result)
  have len : result.length ≤ (TM2Composition.midPoly m).eval w.length := by
    obtain ⟨⟨t,ht⟩,hle⟩ := m.outputsFun x
    change (flip bind m.tm.step)^[t] (some (initList m.tm (w.map m.inputAlphabet.symm))) =
      some (haltList m.tm (result.map m.outputAlphabet.symm)) at ht
    have size := TM2Composition.length_iter m.tm m.tm.k₁ t _ _ ht
    rw [TM2Composition.haltList_stk_self,List.length_map] at size
    have initial := TM2Composition.initList_stk_length_le m.tm (w.map m.inputAlphabet.symm) m.tm.k₁
    rw [List.length_map] at initial
    apply size.trans
    simpa [TM2Composition.midPoly] using (Nat.add_le_add initial (Nat.mul_le_mul_left _ hle))
  apply Classical.choice
  change Nonempty (TM2OutputsInTime machine (List.map id w)
    (some (List.map id (BitstringEncoding.delimit result ++ w))) (time.eval w.length))
  erw [List.map_id,List.map_id]
  obtain ⟨t,ht,ht'⟩ := run
  refine ⟨⟨⟨t,?_⟩,?_⟩⟩
  · change (flip bind machine.step)^[t] (some (initList machine w)) =
      some (haltList machine (BitstringEncoding.delimit result ++ w))
    rw [hi,he]
    exact ht'
  · change t ≤ 2*w.length + 2 + m.time.eval w.length + (2*result.length+3) at ht
    simp [time]; omega

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Local PrefixVerifier ComplexityTheory

abbrev Cursor := Word × Word × Word

def pairCode (z : Word × Word) := frame z.1 (encode z.2)
def cursorCode (z : Cursor) := frame z.1 (frame z.2.1 (encode z.2.2))
def arguments (z : Cursor) : Cursor := (z.2.1,z.1,z.2.2.tail)
def advance (step : Loop.Update) (z : Cursor) : Word :=
  match z.2.2 with
  | [] => false :: encode z.1
  | _ :: t => true :: cursorCode (step (z.2.1,z.1,t),z.2.1,t)

def chunkRule (bits : Bool → Word) (last : Word) : Rule := ⟨bits,bits,fun _ => last⟩
def dropRule := chunkRule (fun _ => []) []
def framed := chunkRule fieldBit [false]
def plain := chunkRule singleBit []
def tailRule : Rule := ⟨fun _ => [],singleBit,fun _ => []⟩

private theorem seen (r : Rule) (s : Word) :
    r.render true s = s.flatMap r.more ++ r.close true := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [Rule.render,Rule.chunk,ih,List.append_assoc]

private theorem chunks (bits : Bool → Word) (last s : Word) :
    (chunkRule bits last).render false s = s.flatMap bits ++ last := by
  cases s with
  | nil => rfl
  | cons b s => simp [Rule.render,Rule.chunk,chunkRule,seen,List.append_assoc]

private theorem dropRule_r (s : Word) : dropRule.render false s = [] := by
  rw [dropRule,chunks]
  induction s with
  | nil => rfl
  | cons b s ih => exact ih

private theorem plain_r (s : Word) : plain.render false s = encode s := by
  rw [plain,chunks,List.append_nil]
  induction s with
  | nil => rfl
  | cons b s ih => simp [encode_cons,ih]

private theorem frame_r (s rest : Word) : framed.render false s ++ rest = frame s rest := by
  rw [framed,chunks]
  induction s with
  | nil => rfl
  | cons b s ih => simpa [frame_cons,List.append_assoc] using congrArg (fieldBit b ++ ·) ih

private theorem tail_r (s : Word) : tailRule.render false s = encode s.tail := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := plain_r t
    rw [plain,chunks] at h
    simpa [Rule.render,Rule.chunk,tailRule,seen] using h

private def projectInput := field dropRule (field plain (terminal dropRule))
private def formatArgs := field framed (field framed (field dropRule (terminal tailRule)))
private def liveRule : Rule := ⟨fun _ => [],fun _ => [],fun seen => [seen]⟩
private def lookFuel := field dropRule (field dropRule (field dropRule (terminal liveRule)))

private theorem isLive (s : Word) : liveRule.render false s = [!s.isEmpty] := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := dropRule_r t
    rw [dropRule,chunks,List.append_nil] at h
    simp [Rule.render,Rule.chunk,liveRule,seen,h]

private def yesRule : Rule :=
  ⟨fun b => true :: fieldBit b,fieldBit,fun seen => if seen then [false] else [true,false]⟩

private theorem yes_r (s r : Word) : yesRule.render false s ++ r = true :: frame s r := by
  cases s with
  | nil => rfl
  | cons b t =>
    have h := frame_r t r
    rw [framed,chunks] at h
    simpa [Rule.render,Rule.chunk,yesRule,seen,frame_cons,List.append_assoc] using
      congrArg (fun w => true :: (fieldBit b ++ w)) h

private def yesScan := field yesRule (field dropRule (field framed (terminal tailRule)))
private def noScan := field (chunkRule (fun _ => []) [false]) (field plain (field dropRule (terminal dropRule)))

private theorem projectPoly : Poly cursorCode encode (fun z => z.2.1) := by
  apply projectInput.polynomial
  rintro ⟨s,x,f⟩
  change projectInput.output (frame s (frame x (encode f))) = _
  rw [projectInput,field_output,field_output,terminal_output,dropRule_r,dropRule_r,plain_r]; simp

private theorem argPoly : Poly cursorCode cursorCode arguments := by
  have hp := retain projectPoly
  have second : Poly (savedEncoding cursorCode encode) cursorCode
      (fun z : Word × Cursor => (z.1,z.2.1,z.2.2.2.tail)) := by
    apply formatArgs.polynomial
    rintro ⟨x',s,x,f⟩
    change formatArgs.output (frame x' (frame s (frame x (encode f)))) =
      frame x' (frame s (encode f.tail))
    rw [formatArgs,field_output,field_output,field_output,terminal_output,dropRule_r,List.nil_append,
      tail_r,frame_r,frame_r]
  exact compose hp second

private theorem fuelPoly : Poly (savedEncoding cursorCode encode) bit
    (fun z : Word × Cursor => !z.2.2.2.isEmpty) := by
  apply lookFuel.polynomial
  rintro ⟨s',s,x,f⟩
  change lookFuel.output (frame s' (frame s (frame x (encode f)))) = [!f.isEmpty]
  rw [lookFuel,field_output,field_output,field_output,terminal_output,dropRule_r,dropRule_r,dropRule_r,isLive]
  simp

private def choose (z : Bool × Word × Cursor) : Word :=
  let (live,s',s,x,f) := z
  if live then true :: cursorCode (s',x,f.tail) else false :: encode s

private theorem choosePoly : Poly (tagged (savedEncoding cursorCode encode)) id choose := by
  apply (branch yesScan noScan).polynomial
  rintro ⟨b,s',s,x,f⟩
  change (branch yesScan noScan).output (b :: frame s' (frame s (frame x (encode f)))) = _
  rw [branch_run]
  cases b with
  | false =>
    have skip := dropRule_r s'
    rw [dropRule,chunks,List.append_nil] at skip
    simp only [Bool.false_eq_true,if_false,noScan,field_output,terminal_output,dropRule_r,plain_r,
      chunks,skip,List.nil_append,List.append_nil]
    rfl
  | true =>
    simp only [if_true,yesScan,field_output,terminal_output,dropRule_r,List.nil_append,tail_r,frame_r,yes_r]
    rfl

theorem advancePoly (step : Loop.Update) (hs : IsPolyTime step) :
    Poly cursorCode id (advance step) := by
  have hp : Poly cursorCode encode step := hs
  have combined := compose (compose (retain (compose argPoly hp)) (Record.polynomial fuelPoly)) choosePoly
  let built := fun z : Cursor => choose (!z.2.2.isEmpty,step (arguments z),z)
  have he : built = advance step := by
    funext ⟨s,x,f⟩; cases f <;> rfl
  rw [← he]; exact combined

theorem beginPoly (init : Word × Word → Word) (h : IsPolyTime init) :
    Poly pairCode cursorCode (fun z => (init z,z)) :=
  retain (show Poly pairCode encode init from h)

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction.Iteration
open Turing PrefixVerifier PrefixVerifier.Machine Local ComplexityTheory

private theorem encoded_length (s : Word) : (encode s).length = 3*s.length := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    rw [encode_cons,List.length_append,ih]
    change 3+3*t.length = 3*(t.length+1)
    omega

theorem cursor_length (s x f : Word) :
    (cursorCode (s,x,f)).length = 6*s.length+6*x.length+3*f.length+2 := by
  simp only [cursorCode,frame,List.length_append,BitstringEncoding.length_delimit,encoded_length]
  omega

/-- The encoding charges six bits per state bit and three per fuel bit. Charging six
for both gives a quantity that cannot increase when one fuel bit is consumed. -/
def weight (s x f : Word) := 6*s.length + 6*x.length + 6*f.length + 2

private theorem fits (s x f : Word) : (cursorCode (s,x,f)).length ≤ weight s x f := by
  rw [cursor_length]; unfold weight; omega

private theorem fullRun (step : Loop.Update) (grow : ∀ x s f, (step (x,s,f)).length ≤ s.length+1)
    (m : TM2ComputableInPolyTime cursorCode id (advance step)) (x s f : Word)
    (k : Nat) (within : weight s x f ≤ k) :
    Run (transition m.tm m.inputAlphabet m.outputAlphabet .iterate)
      (entry m.tm m.inputAlphabet [] (cursorCode (s,x,f)))
      (stopped m.tm [] (output m.tm m.outputAlphabet (encode (Loop.run step x f s))))
      ((f.length+1)*(m.time.eval k+2*k+3)) := by
  induction f generalizing s with
  | nil =>
    have call := invoke m .iterate [] (s,x,[])
    have stop := finish (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet) (encode s)
    have cost := TM2Composition.eval_mono m.time ((fits s x []).trans within)
    exact (call.trans stop).mono (by simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; omega)
  | cons b f ih =>
    let next := step (x,s,f)
    have remaining : weight next x f ≤ k := by
      have h := grow x s f
      dsimp only [weight,List.length_cons] at within ⊢
      dsimp only [next]; omega
    have cost := TM2Composition.eval_mono m.time ((fits s x (b::f)).trans within)
    have size := (fits next x f).trans remaining
    have call := invoke m .iterate [] (s,x,b::f)
    have cycle := again (M := m.tm) (ei := m.inputAlphabet) (eo := m.outputAlphabet)
      (cursorCode (next,x,f))
    have h := (call.trans cycle).mono (show m.time.eval (cursorCode (s,x,b::f)).length +
        (2*(cursorCode (next,x,f)).length+3) ≤ m.time.eval k+2*k+3 by omega)
    have rest := ih next remaining
    apply (h.trans rest).mono
    let c := m.time.eval k+2*k+3
    change c + (f.length+1)*c ≤ (f.length+1+1)*c
    rw [Nat.succ_mul (f.length+1) c, Nat.add_comm]

private theorem startup (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (w : Word) :
    initList (repeating M ei eo) (w.map ei.symm) = entry M ei [] w := by
  have h₀ : (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) = mem M [] [] [] (empty M) := by
    funext k; rcases k with (_|_|_) | k <;> rfl
  have hi := (TM2Composition.update_nil_eq_initList (repeating M ei eo) (w.map ei.symm)).symm
  change (initList (repeating M ei eo) (w.map ei.symm)).stk =
      Function.update (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) (.inr M.k₀) (w.map ei.symm) at hi
  rw [h₀,upd_old] at hi
  exact congrArg (fun a => (⟨some (.inl M.main),(M.initialState,none),a⟩ : Config M)) hi

private theorem shutdown (M : FinTM2) (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (w : Word) :
    haltList (repeating M ei eo) (w.map eo.symm) = stopped M [] (output M eo w) := by
  have h₀ : (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) = mem M [] [] [] (empty M) := by
    funext k; rcases k with (_|_|_) | k <;> rfl
  have ho := (output_eq (M := repeating M ei eo) (eo := eo) w).symm
  change (haltList (repeating M ei eo) (w.map eo.symm)).stk =
      Function.update (fun k : Tape ⊕ M.K => ([] : List (Γ M k))) (.inr M.k₁) (w.map eo.symm) at ho
  rw [h₀,upd_old] at ho
  exact congrArg (fun a => (⟨none,(M.initialState,none),a⟩ : Config M)) ho

/-- The loop accepts an arbitrary initial state. Its encoded length is already part
of the input to this machine. -/
theorem runPoly (step : Loop.Update) (hs : IsPolyTime step)
    (grow : ∀ x s f, (step (x,s,f)).length ≤ s.length+1) :
    Poly cursorCode encode (fun z => Loop.run step z.2.1 z.2.2 z.1) := by
  obtain ⟨m⟩ := advancePoly step hs
  let scale : Polynomial Nat := 2*Polynomial.X
  let cost := (Polynomial.X+1)*(m.time.comp scale + 2*scale + 3)
  let machine := repeating m.tm m.inputAlphabet m.outputAlphabet
  refine ⟨{ tm := machine, inputAlphabet := m.inputAlphabet, outputAlphabet := m.outputAlphabet,
            time := cost, outputsFun := ?_ }⟩
  rintro ⟨s,x,f⟩
  let n := (cursorCode (s,x,f)).length
  have initBound : weight s x f ≤ 2*n := by dsimp [weight,n]; rw [cursor_length]; omega
  have count : f.length ≤ n := by dsimp [n]; rw [cursor_length]; omega
  apply Classical.choice
  obtain ⟨t,ht,he⟩ := fullRun step grow m x s f (2*n) initBound
  refine ⟨⟨⟨t,?_⟩,?_⟩⟩
  · change (flip bind machine.step)^[t] (some (initList machine ((cursorCode (s,x,f)).map m.inputAlphabet.symm))) =
      some (haltList machine ((encode (Loop.run step x f s)).map m.outputAlphabet.symm))
    dsimp only [machine]
    rw [startup,shutdown]
    exact he
  · change t ≤ cost.eval n
    apply ht.trans
    simpa [cost,scale] using Nat.mul_le_mul_right (m.time.eval (2*n)+2*(2*n)+3) (Nat.succ_le_succ count)

theorem unaryIteration : Loop.UnaryIteration := by
  intro init step hi hs _ grow
  exact compose (beginPoly init hi) (runPoly step hs grow)

end BoundedWitnessReduction.Iteration

namespace BoundedWitnessReduction
open ComplexityTheory

theorem boundedWitnessSearch :
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ R : Verifier, IsPolyTime R →
      ∃ find : Word × Word → Word, IsPolyTime find ∧ ∀ x budget : Word,
        (find (x,budget) = [] ↔ ¬ ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true) ∧
        (find (x,budget) ≠ [] → ∃ w : Word, w.length ≤ budget.length ∧ R (x,w) = true ∧
          find (x,budget) = true :: w) :=
  boundedSearch_of_local_and_iteration Local.localOperations Iteration.unaryIteration

end BoundedWitnessReduction

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2.H1 :=
  BoundedWitnessReduction.boundedWitnessSearch
