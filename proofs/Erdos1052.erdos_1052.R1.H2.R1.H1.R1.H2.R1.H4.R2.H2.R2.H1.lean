import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2

/-! Exclusion of a single repeated odd prime 13 in the binary class 2 modulo 4. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen one_add_le_B B_anti zleaf_form two_pow_of_no_odd_prime not_two_pow_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2 (balance_setup ratio_le_of_le_exp five_dvd_of_mod4_eq2 mersenne_bound_8191 zleaf_mass_beta)

namespace OMA.ThirteenOnly

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then 832 / 723 else
  if p = 31 then 8192 / 7791 else
  if p = 61 then 7936 / 7791 else
  if p = 103 then 16640832 / 16459177 else
  if p = 127 then 832 / 825 else
  if p = 181 then 728 / 723 else
  if p = 223 then 896 / 891 else
  if p = 337 then 2197 / 2187 else
  if p = 487 then 7808 / 7791 else
  if p = 673 then 4381 / 4374 else
  if p = 823 then 16480824 / 16459177 else
  if p = 1663 then 33281664 / 33258337 else
  ((p : ℚ)+1)/((p : ℚ)-1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h103 : p = 103
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  by_cases h181 : p = 181
  · subst p; norm_num [weight]
  by_cases h223 : p = 223
  · subst p; norm_num [weight]
  by_cases h337 : p = 337
  · subst p; norm_num [weight]
  by_cases h487 : p = 487
  · subst p; norm_num [weight]
  by_cases h673 : p = 673
  · subst p; norm_num [weight]
  by_cases h823 : p = 823
  · subst p; norm_num [weight]
  by_cases h1663 : p = 1663
  · subst p; norm_num [weight]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h61, if_neg h103, if_neg h127, if_neg h181, if_neg h223, if_neg h337, if_neg h487, if_neg h673, if_neg h823, if_neg h1663]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem locate {p c M : ℕ} (xs comp bad : List ℕ) (hc : 0 < c) (hp : p.Prime)
    (hd : c ∣ p+1) (hz : p ≠ 13) (hsq : ¬ c*c ∣ p+1)
    (hmin : ∀ b : ℕ, b.Prime → b ≠ 2 → b ∉ ({13} : Finset ℕ) → b ∣ p+1 → c ≤ b)
    (hb : ∀ d ∈ bad, d.Prime ∧ d ≠ 2 ∧ d ≠ 13 ∧ d < c)
    (cert : ∀ k : Fin (M/c+2), let u := c*k.val-1
      u ≠ 13 → ¬ c*c ∣ u+1 → u < M → u ∉ xs →
      u < 2 ∨ (∃ d ∈ comp, 1 < d ∧ d < u ∧ d ∣ u) ∨ (∃ d ∈ bad, d ∣ u+1)) :
    p ∈ xs ∨ M ≤ p := by
  by_cases h : M ≤ p
  · exact Or.inr h
  by_cases hx : p ∈ xs
  · exact Or.inl hx
  obtain ⟨k,hk⟩ := hd
  have hkM : k ≤ M/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm, ← hk]; omega)
  have hv : c*k-1 = p := by omega
  have ht := cert ⟨k,by omega⟩
  simp only [hv] at ht
  rcases ht hz hsq (Nat.lt_of_not_ge h) hx with h2 | ⟨d,_,hd1,hdp,hd⟩ | ⟨d,hd,hdvd⟩
  · exact (not_lt_of_ge hp.two_le h2).elim
  · rcases hp.eq_one_or_self_of_dvd d hd with h1 | he <;> omega
  · obtain ⟨hprime,h2,hz,hlt⟩ := hb d hd
    exact (not_lt_of_ge (hmin d hprime h2 (by simpa using hz) hdvd) hlt).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem path_step {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : ∀ p ∈ P, p ≠ 13) (hK : ∀ c : ℕ, c.Prime → c ∣ 13^e → c ∈ ({13} : Finset ℕ))
    (E : (2^m+1)*(1+13^e)*∏ p ∈ P, (p+1) = 2^(m+1)*13^e*∏ p ∈ P, p) (hm4 : m % 4 = 2) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({13} : Finset ℕ) → r ∣ p+1 → c ≤ r) →
      weight c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*weight p ≤ weight c := by
  obtain ⟨_, fromTwo, unique, noOther, _, noSquare, _, _⟩ := facts hP hK E
  have hd5 := five_dvd_of_mod4_eq2 hm4
  have h5 := fromTwo 5 (by norm_num) (by decide) (by decide) hd5
  intro p hp c _ hd hmin hne
  by_cases h3 : c = 3
  · subst c
    have heq := unique 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hd (by decide)
    subst p
    norm_num [weight]
  by_cases h5c : c = 5
  · subst c
    exact (noOther 5 (by norm_num) (by decide) (by decide) hd5 p hp hd).elim
  by_cases h1663 : c = 1663
  · subst c
    have hx := locate (M := 20000) [] [2, 3, 5, 11, 53] [] (by decide : 0 < 1663) (hP p hp).1 hd (hz p hp)
      (noSquare 1663 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 20000) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 1663)).trans (by norm_num [weight])
  by_cases h823 : c = 823
  · subst c
    have hx := locate (M := 20000) [] [2, 3, 5, 29, 41, 109] [3] (by decide : 0 < 823) (hP p hp).1 hd (hz p hp)
      (noSquare 823 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 20000) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 823)).trans (by norm_num [weight])
  by_cases h673 : c = 673
  · subst c
    have hx := locate (M := 17497) [] [2, 3, 5, 7, 11, 31, 43] [3, 7] (by decide : 0 < 673) (hP p hp).1 hd (hz p hp)
      (noSquare 673 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 17497) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 673)).trans (by norm_num [weight])
  by_cases h487 : c = 487
  · subst c
    have hx := locate (M := 15583) [] [2, 3, 5, 7, 11, 13, 17, 23] [3, 5] (by decide : 0 < 487) (hP p hp).1 hd (hz p hp)
      (noSquare 487 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 15583) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 487)).trans (by norm_num [weight])
  by_cases h337 : c = 337
  · subst c
    have hx := locate (M := 8761) [673] [2, 3, 5, 13, 23, 43, 53] [3] (by decide : 0 < 337) (hP p hp).1 hd (hz p hp)
      (noSquare 337 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl <;> norm_num [weight]
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 8761) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 337)).trans (by norm_num [weight])
  by_cases h223 : c = 223
  · subst c
    have hx := locate (M := 1783) [] [2, 3, 5, 7] [] (by decide : 0 < 223) (hP p hp).1 hd (hz p hp)
      (noSquare 223 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 1783) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans (by norm_num [weight])
  by_cases h181 : c = 181
  · subst c
    have hx := locate (M := 1447) [] [2, 3, 5, 19] [] (by decide : 0 < 181) (hP p hp).1 hd (hz p hp)
      (noSquare 181 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 1447) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 181)).trans (by norm_num [weight])
  by_cases h127 : c = 127
  · subst c
    have hx := locate (M := 3301) [] [2, 3, 5, 11] [3, 5, 7] (by decide : 0 < 127) (hP p hp).1 hd (hz p hp)
      (noSquare 127 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp at hv
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 3301) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 127)).trans (by norm_num [weight])
  by_cases h103 : c = 103
  · subst c
    have hx := locate (M := 2677) [823] [2, 3, 5, 7, 11, 17, 29] [3] (by decide : 0 < 103) (hP p hp).1 hd (hz p hp)
      (noSquare 103 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl <;> norm_num [weight]
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 2677) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 103)).trans (by norm_num [weight])
  by_cases h61 : c = 61
  · subst c
    have hx := locate (M := 1951) [487] [2, 3, 5, 7, 11, 17, 23, 31] [3, 7] (by decide : 0 < 61) (hP p hp).1 hd (hz p hp)
      (noSquare 61 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl <;> norm_num [weight]
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 1951) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 61)).trans (by norm_num [weight])
  by_cases h31 : c = 31
  · subst c
    have hx := locate (M := 991) [61] [2, 3, 5, 7, 13] [3, 5, 7] (by decide : 0 < 31) (hP p hp).1 hd (hz p hp)
      (noSquare 31 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl <;> norm_num [weight]
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 991) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 31)).trans (by norm_num [weight])
  by_cases h7 : c = 7
  · subst c
    have hx := locate (M := 307) [181, 223] [2, 3, 5, 11] [3, 5] (by decide : 0 < 7) (hP p hp).1 hd (hz p hp)
      (noSquare 7 (by norm_num) (by decide) (by decide) p hp) hmin (by decide +kernel) (by decide +kernel)
    rcases hx with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> norm_num [weight]
    · have hB := (weight_bounds (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 307) hv)
      exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℚ) ≤ 1 + 1 / 7)).trans (by norm_num [weight])
  exact (hne (by simp only [weight, if_neg h3, if_neg h5c, if_neg h7, if_neg h31, if_neg h61, if_neg h103, if_neg h127, if_neg h181, if_neg h223, if_neg h337, if_neg h487, if_neg h673, if_neg h823, if_neg h1663])).elim

set_option maxRecDepth 30000 in
private theorem small_seeds {q k j : ℕ} (hp : q.Prime) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hj4 : j < 4) (hlim : q < 50000) (he : q+1 = 2^k * 13^j) :
    q ∈ ({103,337,1663,5407} : Finset ℕ) := by
  have hkle : k < 16 := by
    by_contra h
    have hpow : 2^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h13 : 1 ≤ 13^j := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul hpow h13
    omega
  have cert : ∀ k : Fin 16, ∀ j : Fin 4, let p := 2^k.val * 13^j.val - 1
      1 ≤ k.val → 1 ≤ j.val → p < 50000 → p.Prime → p ∈ ({103,337,1663,5407} : Finset ℕ) := by decide +kernel
  have hc := cert ⟨k,hkle⟩ ⟨j,hj4⟩
  change 1 ≤ k → 1 ≤ j → 2^k*13^j-1 < 50000 → (2^k*13^j-1).Prime → _ at hc
  simpa only [← he, Nat.add_sub_cancel] using hc hk hj (by omega) (by simpa only [←he, Nat.add_sub_cancel] using hp)

private theorem large {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : ∀ p ∈ P, p ≠ 13) (hK : ∀ c : ℕ, c.Prime → c ∣ 13^e → c ∈ ({13} : Finset ℕ))
    (E : (2^m+1)*(1+13^e)*∏ p ∈ P, (p+1) = 2^(m+1)*13^e*∏ p ∈ P, p) (hm4 : m % 4 = 2) (hm : 11 ≤ m) (he : 2 ≤ e) : False := by
  obtain ⟨L, sub, leaves, hbal⟩ := master_gen hP hK (by positivity) E weight
    (fun p hp => weight_bounds (hP p hp).1.two_le) (path_step hP hz hK E hm4)
  have hb (q) (hq : q ∈ L) : 0 < weight q ∧ weight q ≤ ((q : ℚ)+1)/((q : ℚ)-1) :=
    ⟨lt_of_lt_of_le (by positivity) (weight_bounds (hP q (sub hq)).1.two_le).1,
      (weight_bounds (hP q (sub hq)).1.two_le).2⟩
  have hmrs := mersenne_bound_8191 weight (L.filter fun q => ¬ 13 ∣ q+1)
    (fun q hq => (hP q (sub (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hqL,hn⟩ := Finset.mem_filter.mp hq
      apply two_pow_of_no_odd_prime
      intro r hr hr2 hd
      exact hn ((Finset.mem_singleton.mp (leaves q hqL r hr hr2 hd)) ▸ hd))
    (fun q hq => hb q (Finset.mem_filter.mp hq).1) (by norm_num [weight])
  have hker := zleaf_mass_beta (z := 13) (X := 50000) (J := 4) weight (by decide) (by decide) (by decide)
    {103,337,1663,5407} (fun _ _ _ => small_seeds)
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num [weight])
    (L.filter fun q => 13 ∣ q+1) (fun q hq => by
      obtain ⟨hqL, hd⟩ := Finset.mem_filter.mp hq
      have hqP := hP q (sub hqL)
      refine ⟨hqP.1, zleaf_form (by norm_num) (by decide) hqP.1 hqP.2 (leaves q hqL) ?_⟩
      rintro ⟨k,hk⟩
      rw [hk] at hd
      exact (by decide : ¬ (13 : ℕ) ∣ 2) ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow hd))
    (fun q hq => hb q (Finset.mem_filter.mp hq).1)
  have hk0 : 0 ≤ ∏ q ∈ L.filter (fun q => 13 ∣ q+1), weight q :=
    Finset.prod_nonneg fun q hq => (hb q (Finset.mem_filter.mp hq).1).1.le
  have hmr0 : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ 13 ∣ q+1), weight q :=
    Finset.prod_nonneg fun q hq => (hb q (Finset.mem_filter.mp hq).1).1.le
  have hh := mul_le_mul hker hmrs hmr0 (hk0.trans hker)
  rw [Finset.prod_filter_mul_prod_filter_not] at hh
  have hf := add_le_add_left (one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2^11)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm)) 1
  rw [add_comm _ 1, add_comm _ 1] at hf
  have hc := mul_le_mul hf (ratio_le_of_le_exp (by decide : 2 ≤ 13) he)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hpos : 0 ≤ ∏ q ∈ L, weight q := Finset.prod_nonneg fun q hq => (hb q hq).1.le
  have hpos2 : (0 : ℚ) ≤ (1 + 1/2^11) * (1 + 1/(13 : ℚ)^2) := by norm_num
  have hn := hbal.trans (mul_le_mul hc hh hpos hpos2)
  norm_num [weight, Finset.prod_insert] at hn

private theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

/-- Simple primes whose product of `1 + 1/p` is at least `2` cannot all occur: the product over all simple
primes is below `2`. -/

private theorem small {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : ∀ p ∈ P, p ≠ 13) (hK : ∀ c : ℕ, c.Prime → c ∣ 13^e → c ∈ ({13} : Finset ℕ))
    (E : (2^m+1)*(1+13^e)*∏ p ∈ P, (p+1) = 2^(m+1)*13^e*∏ p ∈ P, p) (hm4 : m % 4 = 2) (hm : m < 11) (he : 2 ≤ e) : False := by
  obtain ⟨reach, binary, unique, _, nsq, _, _, _⟩ := facts hP hK E
  have hd5 := five_dvd_of_mod4_eq2 hm4
  have h5 := binary 5 (by norm_num) (by decide) (by decide) hd5
  have h3 := reach 3 (by norm_num) (by decide) (by decide) 5 h5 (by decide)
  have hn11 : 11 ∉ P := fun hx =>
    (by decide : (11 : ℕ) ≠ 5) (unique 3 (by norm_num) (by decide) (by decide) 11 hx 5 h5 (by decide) (by decide))
  let Q := (P.erase 3).erase 5
  have inc : Q ⊆ P := fun _ hq => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
  have parts {α : Type} [CommMonoid α] (f : ℕ → α) :
      ∏ q ∈ P, f q = f 3 * (f 5 * ∏ q ∈ Q, f q) := by
    rw [← Finset.mul_prod_erase P f h3, ← Finset.mul_prod_erase (P.erase 3) f
      (Finset.mem_erase.mpr ⟨by decide, h5⟩)]
  have oddK : Odd (13^e) := Odd.pow (by decide : Odd 13)
  have twice : 2 ∣ (1+13^e) := by simpa only [add_comm 1] using even_iff_two_dvd.mp oddK.add_one
  have oddFact (q) (hq : q ∈ Q) : 2 ∣ q+1 :=
    even_iff_two_dvd.mp ((hP q (inc hq)).1.odd_of_ne_two (hP q (inc hq)).2).add_one
  have budget := not_two_pow_dvd hP (show ¬ 2 ∣ 13^e by
    intro hd
    exact (by decide : ¬ 2 ∣ 13) (Nat.prime_two.dvd_of_dvd_pow hd)) E
  rw [parts (fun q => q+1)] at budget
  have tighten (d : ℕ) (hd : d ∣ ∏ q ∈ Q, (q+1)) (h : 2^(m+2) ∣ 2*(4*(6*d))) : False := by
    apply budget
    have h' := h.trans (mul_dvd_mul twice (Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left 6 hd)))
    simpa only [mul_assoc] using h'.mul_left (2^m+1)
  have hcases : m = 2 ∨ m = 6 ∨ m = 10 := by clear * - hm hm4; omega
  rcases hcases with hm2 | hm6 | hm10
  · subst m
    exact tighten 1 (one_dvd _) (by decide)
  · subst m
    have h16 : ¬ 16 ∣ ∏ q ∈ Q, (q+1) := fun hd => tighten 16 hd (by decide)
    have hcard : Q.card ≤ 3 := by
      by_contra hlt
      have hd : 2^Q.card ∣ ∏ q ∈ Q, (q+1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ oddFact
      exact h16 ((show 2^4 ∣ 2^Q.card from pow_dvd_pow _ (by omega)).trans hd)
    have hQbound : ∏ q ∈ Q, (1 + 1/(q : ℚ)) ≤ (18/17 : ℚ)^3 := by
      by_cases h7 : 7 ∈ Q
      · have hQ : Q = {7} := by
          apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h7)
          intro q hq
          by_contra hn
          have hq7 : q ≠ 7 := fun h => hn (Finset.mem_singleton.mpr h)
          have sub : ({q,7} : Finset ℕ) ⊆ Q := Finset.insert_subset_iff.mpr ⟨hq,Finset.singleton_subset_iff.mpr h7⟩
          have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
          rw [Finset.prod_insert (by simpa using hq7), Finset.prod_singleton] at hd
          exact h16 ((Nat.mul_dvd_mul_right (oddFact _ hq) 8).trans hd)
        rw [hQ, Finset.prod_singleton]
        norm_num
      · have hlo (q) (hq : q ∈ Q) : 17 ≤ q := by
          have hneq := Finset.ne_of_mem_erase hq
          have hneq' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
          have hqp := (hP _ (inc hq)).1
          have hq2 := (hP _ (inc hq)).2
          have hq13 := hz q (inc hq)
          have hq7 : q ≠ 7 := fun h => h7 (h ▸ hq)
          have hq11 : q ≠ 11 := fun h => hn11 (h ▸ inc hq)
          by_contra hh
          have hlt : q < 17 := by omega
          interval_cases q <;> first | contradiction | norm_num at hqp
        calc
          ∏ q ∈ Q, (1 + 1/(q : ℚ)) ≤ ∏ _q ∈ Q, (18/17 : ℚ) := Finset.prod_le_prod
            (fun _ _ => by positivity) (fun q hq => by
              have hq' : (17 : ℚ) ≤ q := by exact_mod_cast hlo q hq
              have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 17) hq'
              linarith)
          _ = (18/17 : ℚ)^Q.card := by rw [Finset.prod_const]
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard
    have be := balance_q hP (show 0 < 13^e by positivity) E
    rw [parts (fun q => 1 + 1/(q : ℚ))] at be
    have hrat := ratio_le_of_le_exp (by decide : 2 ≤ 13) he
    have hX := mul_le_mul hrat hQbound (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
    norm_num at be hX
    linarith
  · subst m
    exact nsq 5 (by norm_num) (by decide) (by decide) (by decide)

/-- No unitary perfect number has this unique repeated odd prime and binary residue class. -/
theorem excluded {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 13) (hm4 : padicValNat 2 n % 4 = 2) : False := by
  have hm : 1 ≤ padicValNat 2 n := by omega
  obtain ⟨P, hp, hz, _, hk, he, E⟩ := balance_setup h (by norm_num : Nat.Prime 13) (by decide) hs hm (by decide)
  by_cases h11 : 11 ≤ padicValNat 2 n
  · exact large hp hz hk E hm4 h11 he
  · exact small hp hz hk E hm4 (Nat.lt_of_not_ge h11) he

end OMA.ThirteenOnly

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n h hs hm _ _ _
  exact (OMA.ThirteenOnly.excluded h hs hm).elim
