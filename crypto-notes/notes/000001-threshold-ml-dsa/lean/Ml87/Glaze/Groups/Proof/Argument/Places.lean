import Ml87.Glaze.Groups.Proof.Argument.Degree
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Places` for keys on small groups.
/-! # The opened positions -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
open scoped ENNReal
variable {κ : Kind}

theorem tall_unit {F : Type} [Field F] {e : Fin 5 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0) :
    IsUnit (Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val)).det := by
  have : (Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val)) = diagonal (fun i => e i ^ 17) * vandermonde e := by
    ext i j; simp [pow_add]
  rw [this, det_mul, det_diagonal]
  exact (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ne i)) (det_vandermonde_ne_zero_iff.2 inj)).isUnit

theorem sum_rows {F : Type} [Field F] (f : Fin 22 → F) :
    ∑ r, f r = ∑ r : Fin 17, f (r.castLE (by norm_num)) + ∑ j : Fin 5, f ⟨17 + j, by omega⟩ :=
  Fin.sum_univ_add (a := 17) (b := 5) f

/-- The verifier's lines meet the sent combinations. -/
theorem leafValues_meet (γ t) {e : Fin 5 → Score} (v : Values κ) (p top) (inj : Injective e) (ne : ∀ i, e i ≠ 0) (i k) :
    ∑ r, e i ^ r.val * (leafValues γ t e v p top).1 k r = (lineOf k (v.1 i) (v.2 i k)).eval (pointAt p) := by
  have solve := congrFun (mulVec_mulVec (fun i => (lineOf k (v.1 i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r)
    (Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val)) (Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val))⁻¹) i
  rw [mul_nonsing_inv _ (tall_unit inj ne), one_mulVec] at solve
  rw [sum_rows, ← eq_sub_iff_add_eq']
  have low (r : Fin 17) : (leafValues γ t e v p top).1 k (r.castLE (by norm_num)) = top k r := dif_pos r.2
  have high (j : Fin 5) : (leafValues γ t e v p top).1 k ⟨17 + j, by omega⟩ = ((Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val))⁻¹ *ᵥ
      fun i => (lineOf k (v.1 i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r) j := by
    refine (dif_neg (by simp)).trans (congrArg _ (Fin.ext ?_))
    simp
  simp only [low, high, Fin.val_castLE]
  exact solve

theorem span_small (κ : Kind) : κ.span < 2 ^ 20 := by cases κ <;> decide
theorem width_pos (κ : Kind) : 0 < κ.width := by cases κ <;> decide
theorem lineOf_degree (k : Fin κ.layers) (col more) : (lineOf k col more).degree < κ.span :=
  degree_lt_iff_le_pred.2 (through_degree (n := κ.width + 20) (span_small κ) _)
/-- A line holds the entry of column `g` at its node. -/
theorem lineOf_eval (col : Fin κ.cols → Score) (more) (g : Fin κ.cols) :
    (lineOf (Fin.ofNat _ (g / κ.width)) col more).eval ((g.val % κ.width + 1 : ℕ) : Score) = col g := by
  have lt := Nat.mod_lt g (width_pos κ)
  refine (through_eval (span_small κ) _ ⟨g % κ.width, lt.trans_le (Nat.le_add_right ..)⟩).trans ((if_pos lt).trans (congrArg _ (Fin.ext ?_)))
  simp only [Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (width_pos κ)).2 g.2), Nat.div_add_mod, Nat.mod_eq_of_lt g.2]

theorem true_values (R : Fin κ.layers → Fin 22 → Score[X]) (e : Fin 5 → Score) (v : Values κ) (d : ∀ k r, (R k r).degree < κ.span)
    (h : κ.span ≤ #(agreeing R e v)) (i g) : v.1 i g = (poly (colsOf R g)).eval (e i) := by
  have same (k) : lineOf k (v.1 i) (v.2 i k) = ∑ r, e i ^ r.val • R k r :=
    eq_of_agree (lineOf_degree ..) ((degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun r _ => (degree_smul_le ..).trans_lt (d k r)))
      h fun p hp => by rw [(mem_filter.1 hp).2 i k]; simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  rw [poly_eval, ← lineOf_eval (v.1 i) (v.2 i _) g, same]
  simp only [eval_finset_sum, eval_smul, smul_eq_mul, colsOf]

/-- A uniform value that is known to lie in `G` falls into `S` with chance `#S / #G` at most. -/
theorem given_mem {α : Type} [Fintype α] [Nonempty α] {T : α → Prop} (G : Finset α) (hG : ∀ w, w ∈ G ↔ T w) {n : ℕ} (pos : 0 < n) (le : n ≤ #G) (S : Finset α) :
    mean (given (Common.unif α) T) (fun w => ind (w ∈ S)) ≤ #S / n := by
  rw [JointTest.Proof.given_unif _ G hG (card_pos.1 (pos.trans_le le)), div_eq_mul_inv]
  refine mean_ind_mem_le _ (fun a => ?_) (S : Set α) _ (Set.encard_coe_eq_coe_finsetCard S).le
  rw [PMF.uniformOfFinset_apply]
  split_ifs
  exacts [ENNReal.inv_le_inv.2 (by exact_mod_cast le), zero_le]

theorem finish_pos : 0 < 16384 * Nat.choose 16384 21 := Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num))
/-- The chance that work and positions lie in a set. -/
theorem finish_mem (S : Finset (Fin 16384 × Finset (Fin 16384))) :
    mean (given (Common.unif (Fin 16384 × Finset (Fin 16384))) fun x => #x.2 = 21) (fun w => ind (w ∈ S)) ≤ #S / (16384 * Nat.choose 16384 21 : ℕ) :=
  given_mem (univ ×ˢ powersetCard 21 univ) (fun w => by simp [mem_powersetCard]) finish_pos
    (by rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]) S

theorem finish_card {w : Fin 16384 × Finset (Fin 16384)}
    (hw : w ∈ (given (Common.unif (Fin 16384 × Finset (Fin 16384))) fun x => #x.2 = 21).support) : #w.2 = 21 := by
  refine given_passes (test := fun x : Fin 16384 × Finset (Fin 16384) => #x.2 = 21) (fun z => ?_) hw
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 16384))) (n := 21) (by simp)
  exact (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left (PMF.mem_support_uniformOfFintype (0, S)) hS

theorem count_inside : Nat.choose 55 21 ^ 10 * 2 ^ 1929 ≤ (16384 * Nat.choose 16384 21) ^ 10 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem count_equal : 16384 * 2 ^ 228 ≤ 16384 * Nat.choose 16384 21 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem ratio_le {a b k : ℕ} (pos₀ : 0 < b) (key : a ^ 10 * 2 ^ k ≤ b ^ 10) {x : ℝ} (hx : x * 10 = -k) : (a : ℝ≥0∞) / b ≤ .ofReal (2 ^ x) := by
  have pos : (0 : ℝ) < b := by exact_mod_cast pos₀
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 10) (by norm_num)).1 ?_)
  have e : ((2 : ℝ) ^ x) ^ 10 = (2 ^ k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← hx, Nat.cast_ofNat]
  rw [e, div_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast key
theorem ratio_pow {a b k : ℕ} (pos : 0 < b) (key : a * 2 ^ k ≤ b) : (a : ℝ≥0∞) / b ≤ 2⁻¹ ^ k := by
  rw [← ENNReal.inv_pow, ENNReal.div_le_iff (Nat.cast_ne_zero.2 pos.ne') (by simp), mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast key

theorem places : Places := by
  refine fun κ => ⟨fun γ t e v p top R inj ne h => mem_filter.2 ⟨mem_univ _, fun i k => ?_⟩, true_values, fun Γ t q n v n' => ⟨fun G c => ?_, fun G => ?_⟩⟩
  · rw [← leafValues_meet γ t v p top inj ne]; simp only [h]
  · refine (mean_ind_mono _ fun w hw h => mem_product.2 ⟨mem_singleton.2 h.1, mem_powersetCard.2 ⟨h.2, finish_card hw⟩⟩).trans
      ((finish_mem ({0} ×ˢ powersetCard 21 G)).trans (le_trans (ENNReal.div_le_div_right ?_ _) (ratio_le finish_pos count_inside (by norm_num))))
    have : κ.span ≤ 56 := by cases κ <;> decide
    rw [card_product, card_singleton, one_mul, card_powersetCard]; exact_mod_cast Nat.choose_le_choose 21 (by omega)
  · have := finish_mem (univ ×ˢ {G})
    simp only [mem_product, mem_univ, true_and, mem_singleton] at this
    refine this.trans ?_
    rw [card_product, card_singleton, mul_one, card_univ, Fintype.card_fin]
    exact ratio_pow finish_pos count_equal

end Glaze.Game.Joined.Argument
