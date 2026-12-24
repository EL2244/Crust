import LowerBounds.Reject.Check.Witness.Local
/-! # How far the stock key shifts a coefficient

A coefficient of `c s` is a sum of 49 terms `± s_k` with `s_k` uniform on `[-4, 4]`. All terms are at least 2 with chance
`3^-49`, so the shift reaches 98 with at least that chance. It reaches 196 only if all terms are 4, with chance `9^-49`. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

theorem stock_prod (f : Fin (5 * 256) → ℤ → ℝ≥0∞) : mean (boxInt 5 (-4) 8) (fun s => ∏ idx, f idx (s idx)) =
    ∏ idx, (9 : ℝ≥0∞)⁻¹ * ∑' t : ℤ, (if -4 ≤ t ∧ t ≤ 4 then 1 else 0) * f idx t := by
  simp only [← ENNReal.tsum_mul_left]
  rw [← tsum_pi_prod fun idx (t : ℤ) => (9 : ℝ≥0∞)⁻¹ * ((if -4 ≤ t ∧ t ≤ 4 then 1 else 0) * f idx t)]
  refine tsum_congr fun s => ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← mul_assoc, prod_const, card_univ, Fintype.card_fin, boxInt_apply]
  refine congrArg (· * ∏ idx, f idx (s idx)) ?_
  by_cases h : ∀ i, -4 ≤ s i ∧ s i ≤ -4 + ((8 : ℕ) : ℤ)
  · rw [if_pos h, prod_eq_one fun i _ => if_pos ⟨(h i).1, by have := (h i).2; omega⟩, mul_one, ENNReal.inv_pow]
    norm_num
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [if_neg h, prod_eq_zero (mem_univ i) (if_neg fun h' => hi ⟨h'.1, by have := h'.2; omega⟩), mul_zero]

/-- All 49 terms of coefficient `i`, with the sign `m`, are at least `lo`. -/
def allAbove (c : Fin 256 → ℤ) (i : Fin (5 * 256)) (m lo : ℤ) (s : Vec 5 ℤ) : Prop :=
  ∀ e, c (i.modNat - e) ≠ 0 → lo ≤ m * coef c i.modNat e * s (finProdFinEquiv (i.divNat, e))

theorem allAbove_mass (c : Fin 256 → ℤ) (hc : IsChallenge c) (i : Fin (5 * 256)) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (n : ℕ) (hn : n ≤ 9) : mean (boxInt 5 (-4) 8) (fun s => if allAbove c i m (5 - n) s then 1 else 0) =
      ((9 : ℝ≥0∞)⁻¹ * n) ^ 49 := by
  let f : Fin (5 * 256) → ℤ → ℝ≥0∞ := fun idx t => if idx.divNat = i.divNat ∧ c (i.modNat - idx.modNat) ≠ 0 then
    (if 5 - (n : ℤ) ≤ m * coef c i.modNat idx.modNat * t then 1 else 0) else 1
  have h1 : ∀ s : Vec 5 ℤ, (if allAbove c i m (5 - n) s then (1 : ℝ≥0∞) else 0) = ∏ idx, f idx (s idx) := by
    intro s
    by_cases h : allAbove c i m (5 - n) s
    · rw [if_pos h, prod_eq_one fun idx _ => ?_]
      by_cases hi : idx.divNat = i.divNat ∧ c (i.modNat - idx.modNat) ≠ 0
      · have := h idx.modNat hi.2
        rw [← hi.1, show finProdFinEquiv (idx.divNat, idx.modNat) = idx from finProdFinEquiv.apply_symm_apply idx]
          at this
        simp only [f]; rw [if_pos hi, if_pos this]
      · simp only [f]; rw [if_neg hi]
    · rw [if_neg h]
      obtain ⟨e, he⟩ := not_forall.1 h
      obtain ⟨he1, he2⟩ := Classical.not_imp.1 he
      refine (prod_eq_zero (mem_univ (finProdFinEquiv (i.divNat, e))) ?_).symm
      simp only [f, (divNat_modNat i.divNat e).1, (divNat_modNat i.divNat e).2]
      rw [if_pos ⟨trivial, he1⟩, if_neg he2]
  have h2 : ∀ idx, (9 : ℝ≥0∞)⁻¹ * ∑' t : ℤ, (if -4 ≤ t ∧ t ≤ 4 then 1 else 0) * f idx t =
      if idx.divNat = i.divNat ∧ c (i.modNat - idx.modNat) ≠ 0 then (9 : ℝ≥0∞)⁻¹ * n else 1 := by
    intro idx
    by_cases hi : idx.divNat = i.divNat ∧ c (i.modNat - idx.modNat) ≠ 0
    · simp only [f, if_pos hi]
      have ha := coef_abs c hc i.modNat idx.modNat
      rw [if_pos hi.2] at ha
      have hs : m * coef c i.modNat idx.modNat = 1 ∨ m * coef c i.modNat idx.modNat = -1 := by
        rcases hm with rfl | rfl <;> rcases (abs_eq (by norm_num)).1 ha with h | h <;> simp [h]
      congr 1
      rcases hs with hs | hs <;> rw [hs]
      · rw [tsum_congr fun t : ℤ => (show _ = if 5 - (n : ℤ) ≤ t ∧ t ≤ 4 then (1 : ℝ≥0∞) else 0 by
          split_ifs <;> first | omega | simp), tsum_interval]
        congr 1; omega
      · rw [tsum_congr fun t : ℤ => (show _ = if -4 ≤ t ∧ t ≤ (n : ℤ) - 5 then (1 : ℝ≥0∞) else 0 by
          split_ifs <;> first | omega | simp), tsum_interval]
        congr 1; omega
    · simp only [f, if_neg hi, mul_one]
      rw [tsum_interval]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)
  simp only [h1]
  rw [stock_prod]
  simp only [h2]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, Fintype.prod_eq_single i.divNat]
  · simp only [(divNat_modNat _ _).1, (divNat_modNat _ _).2, true_and]
    rw [Fintype.prod_equiv (Equiv.subLeft i.modNat) (fun e => if c (i.modNat - e) ≠ 0 then (9 : ℝ≥0∞)⁻¹ * n else 1)
      (fun e => if c e ≠ 0 then (9 : ℝ≥0∞)⁻¹ * n else 1) fun e => rfl, prod_ite, prod_const_one, mul_one, prod_const, hc.2]
  · intro j hj
    refine prod_eq_one fun e _ => if_neg fun h => hj ?_
    rw [← h.1, (divNat_modNat _ _).1]

theorem shift_of_allAbove (c : Fin 256 → ℤ) (hc : IsChallenge c) (i : Fin (5 * 256)) (m lo : ℤ) (s : Vec 5 ℤ)
    (h : allAbove c i m lo s) : 49 * lo ≤ m * scale c s i := by
  rw [scale_apply, mul_sum, ← sum_abs_coef c hc i.modNat, sum_mul]
  refine sum_le_sum fun e _ => ?_
  have ha := coef_abs c hc i.modNat e
  by_cases he : c (i.modNat - e) ≠ 0
  · rw [if_pos he] at ha
    rw [ha, one_mul, ← mul_assoc]; exact h e he
  · rw [if_neg he, abs_eq_zero] at ha
    simp [ha]

theorem allAbove_of_shift (c : Fin 256 → ℤ) (hc : IsChallenge c) (i : Fin (5 * 256)) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (s : Vec 5 ℤ) (hs : ∀ k, -4 ≤ s k ∧ s k ≤ 4) (h : 196 ≤ m * scale c s i) : allAbove c i m 4 s := by
  have hterm : ∀ e, m * (coef c i.modNat e * s (finProdFinEquiv (i.divNat, e))) ≤ |coef c i.modNat e| * 4 := by
    intro e
    have hb := hs (finProdFinEquiv (i.divNat, e))
    have ha := coef_abs c hc i.modNat e
    by_cases he : c (i.modNat - e) ≠ 0
    · rw [if_pos he] at ha
      rw [ha]
      rcases hm with rfl | rfl <;> rcases (abs_eq (by norm_num)).1 ha with h | h <;> rw [h] <;> omega
    · rw [if_neg he, abs_eq_zero] at ha
      simp [ha]
  intro e he
  by_contra hlt
  have ha := coef_abs c hc i.modNat e
  rw [if_pos he] at ha
  have := sum_lt_sum (s := univ) (fun e _ => hterm e) ⟨e, mem_univ e, by rw [ha, ← mul_assoc]; omega⟩
  rw [← sum_mul, sum_abs_coef c hc, ← mul_sum, ← scale_apply] at this
  omega

/-- The stock key reaches the shift `49 (5 - n)`, and its negative, with chance at least `(n/9)^49`. -/
theorem stock_reaches (c : Fin 256 → ℤ) (hc : IsChallenge c) (n : ℕ) (hn : n ≤ 5) :
    Reaches c (boxInt 5 (-4) 8) (49 * (5 - n)) (((9 : ℝ≥0∞)⁻¹ * n) ^ 49) := by
  intro i
  constructor
  · rw [← allAbove_mass c hc i 1 (Or.inl rfl) n (by omega)]
    refine mean_mono _ fun s _ => ?_
    by_cases h : allAbove c i 1 (5 - n) s
    · rw [if_pos h, if_pos (by have := shift_of_allAbove c hc i _ _ s h; omega)]
    · rw [if_neg h]; exact zero_le
  · rw [← allAbove_mass c hc i (-1) (Or.inr rfl) n (by omega)]
    refine mean_mono _ fun s _ => ?_
    by_cases h : allAbove c i (-1) (5 - n) s
    · rw [if_pos h, if_pos (by have := shift_of_allAbove c hc i _ _ s h; omega)]
    · rw [if_neg h]; exact zero_le

/-- Some coefficient of the shift passes 195 with chance at most `2560 · 9^-49`. -/
theorem stock_passes (c : Fin 256 → ℤ) (hc : IsChallenge c) :
    mean (boxInt 5 (-4) 8) (fun s => if ∀ i, |scale c s i| ≤ (195 : ℕ) then 0 else 1) ≤ 2560 * (9 : ℝ≥0∞)⁻¹ ^ 49 := by
  let ind : Fin (5 * 256) → ℤ → Vec 5 ℤ → ℝ≥0∞ := fun i m s => if allAbove c i m (5 - (1 : ℕ)) s then 1 else 0
  have hm : ∀ i m, m = 1 ∨ m = -1 → mean (boxInt 5 (-4) 8) (ind i m) = (9 : ℝ≥0∞)⁻¹ ^ 49 := fun i m h => by
    rw [allAbove_mass c hc i m h 1 (by norm_num), Nat.cast_one, mul_one]
  refine (mean_mono (g := fun s => ∑ i, (ind i 1 s + ind i (-1) s)) _ fun s hs => ?_).trans (le_of_eq ?_)
  · by_cases h : ∀ i, |scale c s i| ≤ (195 : ℕ)
    · rw [if_pos h]; exact zero_le
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.1 h
      refine le_trans ?_ (single_le_sum (f := fun i => ind i 1 s + ind i (-1) s) (fun _ _ => zero_le) (mem_univ i))
      rw [box_key_support] at hs
      rcases lt_abs.1 (not_le.1 hi) with h1 | h1
      · exact le_add_right (if_pos (allAbove_of_shift c hc i 1 (Or.inl rfl) s hs (by omega))).ge
      · exact le_add_left (if_pos (allAbove_of_shift c hc i (-1) (Or.inr rfl) s hs (by omega))).ge
  · have : mean (boxInt 5 (-4) 8) (fun s => ∑ i, (ind i 1 s + ind i (-1) s)) =
        ∑ i, mean (boxInt 5 (-4) 8) fun s => ind i 1 s + ind i (-1) s := by
      unfold mean
      simp only [mul_sum]
      exact Summable.tsum_finsetSum fun i _ => ENNReal.summable
    rw [this]
    simp only [mean_add, hm _ 1 (Or.inl rfl), hm _ (-1) (Or.inr rfl)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul, ← mul_assoc]
    norm_num

end LowerBounds.Reject.Check
