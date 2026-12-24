import MirroredPick.Proof.Folds
/-! # Covers and folds: witnesses and controls -/
noncomputable section
namespace MirroredPick.Witness
open Classical Finset Function Common Polynomial
open scoped ENNReal

/-- The pairs form a field of `P²` elements, in which `ω² = 3`. -/
theorem ext_field : IsField Ext ∧ Fintype.card Ext = P ^ 2 ∧ (.omega : Ext) * .omega = 3 :=
  ⟨Field.toIsField Ext, card_Ext, QuadraticAlgebra.omega_mul_omega_eq_mk⟩

/-- The adversary that reports the masked sums truly and adds `ε` to each pair of openings. -/
def shifts {m p : ℕ} (y : Fin p → ZMod P × ZMod P) (ε : ZMod P × ZMod P) (_ : Fin 2 → Fin m → Ext) (o : Places p → Ext) :
    PMF ((Places p → Ext) × (Fin p → ZMod P × ZMod P)) := pure (o, fun i => y i + ε)

theorem shifts_vector {m p : ℕ} (ω Δ : Ext) (γ : Fin 2 → Fin m → Ext) (e : Fin m → ZMod P) (y : Fin (p + 1) → ZMod P × ZMod P)
    (ε : ZMod P × ZMod P) (o : Places (p + 1) → Ext) :
    vector ω Δ (covered ω Δ γ e y - o) o (fun i => y i + ε) = 0 ↔
      (∀ j, Δ * ∑ i, γ j i * .C (e i) = 0) ∧ Δ * pair ω ε = 0 := by
  have add (a b : ZMod P × ZMod P) : pair ω (a + b) = pair ω a + pair ω b := by
    simp only [pair, Prod.fst_add, Prod.snd_add, QuadraticAlgebra.C_add]; ring
  rw [funext_iff, Sum.forall]
  simp only [vector, covered, Pi.sub_apply, Pi.zero_apply, sub_add_cancel, add, mul_add, sub_add_cancel_left, neg_eq_zero,
    forall_const]

theorem shifted_ne {p : ℕ} (y : Fin (p + 1) → ZMod P × ZMod P) {ε : ZMod P × ZMod P} (hε : ε ≠ 0) : (fun i => y i + ε) ≠ y :=
  fun h => hε (by simpa using congrFun h 0)

/-- The term `P^-2` is met: on a fold for eight values, one guess at the key wins with just this chance. -/
theorem guess_wins (y : Fin 4 → ZMod P × ZMod P) :
    (cover (m := 16) .omega 0 y (shifts y (1, 0))).toOuterMeasure
      {z | ((0 : Fin 16 → ZMod P) ≠ 0 ∨ z.2 ≠ y) ∧ coords z.1 = 0} = (P : ℝ≥0∞)⁻¹ ^ 2 := by
  have hε : ((1, 0) : ZMod P × ZMod P) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hc : pair .omega (1, 0) ≠ 0 := fun h => hε (pair_injective (h.trans (by rw [pair_omega]; rfl)))
  rw [cover_eq]
  simp only [shifts, mean_pure', coords_eq_zero, shifts_vector, shifted_ne y hε, ne_eq, not_false_eq_true, or_true, true_and, Pi.zero_apply,
    QuadraticAlgebra.C_zero, mul_zero, sum_const_zero, forall_const, guess hc, mean_const]

/-- The term `P^-4` is needed: with an earlier error and true reports the vector is zero with a chance over `P^-2`. -/
theorem weights_win {e : Fin 16 → ZMod P} (he : e ≠ 0) (y : Fin 4 → ZMod P × ZMod P) :
    (P : ℝ≥0∞)⁻¹ ^ 2 < (cover .omega e y (shifts y 0)).toOuterMeasure {z | (e ≠ 0 ∨ z.2 ≠ y) ∧ coords z.1 = 0} := by
  have p0 : (P : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have p1 : (P : ℝ≥0∞)⁻¹ ^ 2 < 1 :=
    pow_lt_one' (ENNReal.inv_lt_one.2 (by exact_mod_cast (Fact.out : Nat.Prime P).one_lt)) two_ne_zero
  have z : pair .omega 0 = 0 := by rw [pair_omega]; rfl
  rw [cover_eq]
  simp only [shifts, mean_pure', coords_eq_zero, shifts_vector, he, ne_eq, not_false_eq_true, true_or, true_and, z, mul_zero, and_true,
    mean_const]
  have low (γ : Fin 2 → Fin 16 → Ext) :
      (P : ℝ≥0∞)⁻¹ ^ 2 + (1 - (P : ℝ≥0∞)⁻¹ ^ 2) * ind ((fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0) ≤
        mean (unif Ext) fun Δ => ind (∀ j, Δ * ∑ i, γ j i * .C (e i) = 0) := by
    by_cases h : (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0
    · rw [ind_pos h, mul_one, add_tsub_cancel_of_le p1.le]
      exact le_mean _ fun Δ _ => (ind_pos fun j => by rw [congrFun h j, Pi.zero_apply, mul_zero]).ge
    · rw [ind_neg h, mul_zero, add_zero, ← unif_Ext 0, ← mean_ind_eq]
      exact mean_ind_mono _ fun Δ _ hΔ j => by rw [hΔ, zero_mul]
  refine lt_of_lt_of_le ?_ (mean_mono _ fun γ _ => low γ)
  rw [mean_add, mean_const, mean_mul, weights_vanish he]
  exact ENNReal.lt_add_right p1.ne_top (mul_ne_zero (tsub_pos_of_lt p1).ne' (pow_ne_zero _ p0))

/-- Control: with `ω = 2` in the base field, the errors `2` and `-1` of one round cancel, and the vector is always zero. -/
theorem omega_needed (y : Fin 4 → ZMod P × ZMod P) : (cover (m := 16) (.C 2) 0 y (shifts y (2, -1))).toOuterMeasure
    {z | ((0 : Fin 16 → ZMod P) ≠ 0 ∨ z.2 ≠ y) ∧ coords z.1 = 0} = 1 := by
  have hε : ((2, -1) : ZMod P × ZMod P) ≠ 0 := fun h => one_ne_zero (neg_eq_zero.1 (congrArg Prod.snd h))
  have hc : pair (.C 2) (2, -1) = 0 := by ext <;> simp [pair]
  rw [cover_eq]
  simp only [shifts, mean_pure', coords_eq_zero, shifts_vector, shifted_ne y hε, ne_eq, not_false_eq_true, or_true, true_and, Pi.zero_apply,
    QuadraticAlgebra.C_zero, mul_zero, sum_const_zero, forall_const, hc, ind_pos, mean_const]

/-- The adversary that makes both places false, with the guess `0` at the key in the first and `1` in the second. -/
def guesses (y : Fin 2 → ZMod P × ZMod P) (_ : Fin 2 → Fin 16 → Ext) (o : Places 2 → Ext) :
    PMF ((Places 2 → Ext) × (Fin 2 → ZMod P × ZMod P)) :=
  pure (Sum.elim (fun j => o (.inl j)) fun i => o (.inr i) + ![0, 1] i, fun i => y i + (1, 0))

/-- The term `p P^-2` is met: under keys for four values, on two places, two guesses win with the chance `2 P^-2`. -/
theorem two_guesses_win (y : Fin 2 → ZMod P × ZMod P) : (cover .omega 0 y (guesses y)).toOuterMeasure
    {z | ∃ i, ((0 : Fin 16 → ZMod P) ≠ 0 ∨ z.2 i ≠ y i) ∧ own z.1 i = 0} = 2 * (P : ℝ≥0∞)⁻¹ ^ 2 := by
  have ne (i) : y i + (1, 0) ≠ y i := fun h => one_ne_zero (by simpa using congrArg Prod.fst h : (1 : ZMod P) = 0)
  have add (a : ZMod P × ZMod P) : pair .omega (a + (1, 0)) = pair .omega a + 1 := by
    rw [pair_omega, pair_omega]; ext <;> simp <;> rfl
  have key (Δ : Ext) (a o g : Ext) : Δ * a - o + (o + g) - Δ * (a + 1) = 0 ↔ Δ = g :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  rw [cover_eq]
  simp only [guesses, mean_pure', own_eq_zero, ne, ne_eq, not_false_eq_true, or_true, true_and, vector, covered, Pi.sub_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, QuadraticAlgebra.C_zero, mul_zero, sum_const_zero, sub_add_cancel,
    forall_const, add, key, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, mean_const]
  rw [two_mul]
  nth_rw 1 [← unif_Ext 0]
  rw [← unif_Ext 1, ← mean_ind_eq, ← mean_ind_eq, ← mean_add]
  refine mean_congr _ fun Δ _ => ?_
  by_cases h0 : Δ = 0
  · simp [ind, h0]
  · simp [ind, h0]

/-- Three folds meet the premise: 8 and 16 values in a cover, and three lists of 17 in a release. -/
theorem folds_met : (∀ x : Fin 12 → ZMod P, x ≠ 0 → masks 1 8 19 x = unif _) ∧
    (∀ x : Fin 20 → ZMod P, x ≠ 0 → masks 1 16 35 x = unif _) ∧ ∀ x : Fin 20 → ZMod P, x ≠ 0 → masks 3 17 36 x = unif _ :=
  ⟨fun x hx => (fold 1 8 12 (by decide) x).trans (if_neg hx), fun x hx => (fold 1 16 20 (by decide) x).trans (if_neg hx),
    fun x hx => (fold 3 17 20 (by decide) x).trans (if_neg hx)⟩

/-- A vector of `d + 1` coordinates, the last of them 1, that vanishes at `d` given points. -/
theorem exists_roots (s : Finset ℕ) {d : ℕ} (hs : #s = d) :
    ∃ x : Fin (d + 1) → ZMod P, x (Fin.last d) = 1 ∧ ∀ j ∈ s, atPoint x j = 0 := by
  let q : (ZMod P)[X] := ∏ r ∈ s, (X - C (r : ZMod P))
  have hq : q.Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C _
  have hd : q.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, hs, smul_eq_mul, mul_one]
  refine ⟨fun i => q.coeff i, by simpa [← hd] using hq.coeff_natDegree, fun j hj => ?_⟩
  have : q.eval (j : ZMod P) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero hj (by simp)
  rw [eval_eq_sum_range, hd] at this
  rw [atPoint, Fin.sum_univ_eq_sum_range fun i => q.coeff i * (j : ZMod P) ^ i, this]

/-- Control: on `w + d - 2` points some nonzero vector gives masks that are not uniform. -/
theorem points_needed (c w d : ℕ) (hc : 0 < c) (hw : 0 < w) (hd : 0 < d) :
    ∃ x : Fin d → ZMod P, x ≠ 0 ∧ masks c w (w + d - 2) x ≠ unif _ := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 hw
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 hd
  obtain ⟨x, x1, x0⟩ := exists_roots (Icc 1 d) (d := d) (by simp)
  obtain ⟨z, z1, z0⟩ := exists_roots (Icc (d + 1) (d + w)) (d := w) (by simp)
  refine ⟨x, fun h => one_ne_zero (x1.symm.trans (congrFun h _)), fun h => ?_⟩
  have hs : (fun _ => Pi.single (Fin.last w) 1) ∈ (masks c (w + 1) (w + 1 + (d + 1) - 2) x).support := by
    rw [h]; exact PMF.mem_support_uniformOfFintype _
  rw [masks_eq, PMF.mem_support_map_iff] at hs
  obtain ⟨key, -, e⟩ := hs
  have e1 := congrArg (fun t => ∑ i, z i * t ⟨0, hc⟩ i) e
  simp only [mul_sum] at e1
  rw [sum_comm, sum_eq_single (Fin.last w) (fun i _ h => by simp [h]) (by simp), Pi.single_eq_same, z1, one_mul,
    sum_eq_zero] at e1
  · exact zero_ne_one e1
  intro j _
  simp only [← mul_assoc, ← sum_mul]
  by_cases hj : j.val + 1 ≤ d
  · rw [x0 _ (mem_Icc.2 ⟨by omega, hj⟩), mul_zero]
  · have := z0 (j.val + 1) (mem_Icc.2 ⟨by omega, by have := j.2; omega⟩)
    rw [atPoint] at this
    rw [this, zero_mul, zero_mul]

end MirroredPick.Witness
