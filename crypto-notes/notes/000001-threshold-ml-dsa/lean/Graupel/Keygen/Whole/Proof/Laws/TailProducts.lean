import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Laws.LengthTail
import Graupel.Proof.NoiseTailHeavy
import Graupel.Proof.RealEmbed
/-! # Key generation: the tails of the square of sk and of the products of the lock secrets with ok -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Real Common Common.Subgaussian
open Graupel.Proof.Rows (eltL eltL_apply elt_bijective elt_parts)
open Graupel.Proof.Noise.Tail (mean_sparse mean_parts)
open Graupel.Proof.Up.Sums.Wit (trit_small of_each small_le)
open Checks (P')
open scoped ENNReal
namespace Products

theorem mean_made (F : Made → ℝ≥0∞) : mean Made.law F = mean (partsOf sparseTernary) fun sk => mean (coefficientsOf ternary) fun ok =>
    mean (each 5 fun _ => lockSecret) fun g => mean Stock.key fun s => F ⟨sk, ok, g, s⟩ := by
  simp only [Made.law, mean_bind', mean_pure']
theorem tested_zero (κ : Made) : κ.tested 0 = ∑ a, ∑ k, invFun RingSk.element (RingSk.element κ.sk ^ 2) a k ^ 2 := by
  simp only [Made.tested, Made.value, Matrix.cons_val_zero]
theorem sum_cells (f : Fin 15360 → ℤ) : ∑ k, f k = ∑ i : Fin 256, ∑ p : Fin 60, f ⟨256 * p + i, by omega⟩ := by
  rw [← (finProdFinEquiv (m := 60) (n := 256)).sum_comp f, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => congrArg f (Fin.ext (add_comm ..))
theorem exp_le_two {x : ℝ} (n : ℕ) (h : 0.6931471808 * n ≤ x) : exp (-x) ≤ 1 / 2 ^ n := by
  rw [one_div, exp_neg, ← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_nat_mul]
  exact inv_anti₀ (exp_pos _) (exp_le_exp.2 (by nlinarith [log_two_lt_d9, n.cast_nonneg (α := ℝ)]))

/-! ## The square of sk -/
theorem read_sk (y : RingSk) : invFun RingSk.element y =
    (LinearEquiv.ofBijective eltL (funext eltL_apply ▸ elt_bijective)).symm y := by
  rw [LinearEquiv.eq_symm_apply, LinearEquiv.ofBijective_apply, eltL_apply]; exact rightInverse_invFun elt_bijective.2 y
theorem read_sk_mul (v : Parts) (y : RingSk) (a' k') : invFun RingSk.element (RingSk.element v * y) a' k' =
    ∑ a, ∑ k, v a k * invFun RingSk.element (RingSk.zeta5 ^ 2 ^ a.val * RingSk.ofOk (RingOk.basis k) * y) a' k' := by
  simp only [read_sk, elt_parts, RingOk.element, map_sum, map_zsmul, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
theorem square_le (spread : SpreadSk) (v : Parts) :
    ∑ a, ∑ k, invFun RingSk.element (RingSk.element v ^ 2) a k ^ 2 ≤ 628992 * (∑ a, ∑ k, v a k ^ 2) ^ 2 := by
  simp only [sq (RingSk.element v), read_sk_mul v (RingSk.element v)]
  refine (combined_le₂ v _).trans ?_
  rw [sq (∑ a, ∑ k, v a k ^ 2), ← mul_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_congr rfl fun a _ => sum_cells _, sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun i _ => spread v i).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; rfl
theorem weight_tail : mean (partsOf sparseTernary) (fun v => if ∑ a, ∑ k, (v a k : ℝ) ^ 2 ≤ 5100 then 0 else 1) ≤
    .ofReal (1 / 2 ^ 200) := by
  have quarter : exp (1 / 4) ≤ 1.29 := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (by
    rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9])
  refine (Subgaussian.markov _ _ (t := 1 / 4) (by norm_num) _).trans ?_
  simp only [mul_sum, ofReal_exp_sum]
  rw [mean_parts sparseTernary fun _ _ z => .ofReal (exp (1 / 4 * (z : ℝ) ^ 2)),
    mean_sparse (f := fun z => exp (1 / 4 * (z : ℝ) ^ 2)) fun _ => (exp_pos _).le]
  refine (mul_le_mul' le_rfl (prod_le_prod' fun _ _ => prod_le_prod' fun _ _ =>
    ENNReal.ofReal_le_ofReal (q := exp (0.29 / 16)) ?_)).trans ?_
  · refine le_trans ?_ (add_one_le_exp _)
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, neg_sq, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, exp_zero]
    linarith
  · simp only [← ofReal_exp_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← neg_neg (_ + _)]
    exact ENNReal.ofReal_le_ofReal (exp_le_two 200 (by norm_num))

/-! ## The products with ok -/
theorem read_ok (y : RingOk) : invFun RingOk.element y = RingOk.elementL.symm y := by
  rw [LinearEquiv.eq_symm_apply, RingOk.elementL_apply]; exact rightInverse_invFun RingOk.element_bijective.2 y
theorem read_ok_mul (v : Coefficients) (y : RingOk) (c) :
    invFun RingOk.element (RingOk.element v * y) c = ∑ k, v k * invFun RingOk.element (RingOk.basis k * y) c := by
  simp only [read_ok, RingOk.element, map_sum, map_zsmul, sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
/-- The mark of the 960 places that a lock secret fills. -/
def low (k : Fin 15360) : ℤ := if k.val % 256 < 16 then 1 else 0
theorem sum_low (f : Fin 15360 → ℤ) {B : ℤ} (h : ∀ i : Fin 256, ∑ p : Fin 60, f ⟨256 * p + i, by omega⟩ ≤ B) :
    ∑ k, low k * f k ≤ 16 * B := by
  have count : ∑ i : Fin 256, (if i.val < 16 then 1 else 0 : ℤ) = 16 := by decide +kernel
  rw [sum_cells, ← count, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have e (p : Fin 60) : (256 * p.val + i.val) % 256 = i := by omega
  simp only [low, e, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (by split_ifs <;> norm_num)
/-- A vector of values in [-1, 1] on the marked places. -/
def Sparse (D : Coefficients) : Prop := ∀ k, |D k| ≤ 1 ∧ D k * low k = D k
theorem Sparse.weight {D : Coefficients} (h : Sparse D) : ∑ k, D k ^ 2 ≤ 960 := by
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_low (fun _ => 1) (B := 60) fun _ => by simp)
  have := (sq_le_one_iff_abs_le_one _).2 (h k).1
  have e := (h k).2
  unfold low at e ⊢
  split_ifs at e ⊢
  · simpa using this
  · rw [← e]; simp
theorem sparse_lock {g : LockSecret} (h : g ∈ lockSecret.support) : Sparse (lockInRows g) := fun k => by
  have small (i) : |g i| ≤ 1 := by
    have := of_each h i
    split_ifs at this
    · exact trit_small this
    · rw [(PMF.mem_support_pure_iff ..).1 this]; simp
  simp only [lockInRows, low]
  split_ifs
  · exact ⟨small _, mul_one _⟩
  · simp
theorem Sparse.stretch (spread : SpreadOk) {D : Coefficients} (h : Sparse D) (x : Coefficients) :
    ∑ c, invFun RingOk.element (RingOk.element D * RingOk.element x) c ^ 2 ≤ 960 * (16 * (273 * ∑ k, x k ^ 2)) := by
  have e (c) : invFun RingOk.element (RingOk.element D * RingOk.element x) c =
      ∑ k, D k * (low k * invFun RingOk.element (RingOk.basis k * RingOk.element x) c) := by
    rw [read_ok_mul]; exact sum_congr rfl fun k _ => by rw [← mul_assoc, (h k).2]
  have one (k) : low k ^ 2 = low k := by unfold low; split_ifs <;> rfl
  simp only [e]
  refine (combined_le D _).trans (mul_le_mul h.weight ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  simp only [mul_pow, one, ← mul_sum]
  exact sum_low _ (spread x)
theorem Sparse.trace (spread : SpreadOk) {D : Coefficients} (h : Sparse D) :
    ∑ c, ∑ k, invFun RingOk.element (RingOk.basis k * RingOk.element D) c ^ 2 ≤ 256 * (273 * 960) := by
  rw [sum_comm, sum_cells]
  refine (sum_le_card_nsmul _ _ (273 * 960) fun i _ => (spread D i).trans (by linarith [h.weight])).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
theorem product_tail (spread : SpreadOk) {D : Fin 5 → Coefficients} (h : ∀ j, Sparse (D j)) :
    mean (coefficientsOf ternary) (fun x => ind (52000 ^ 2 <
      ∑ j, ∑ c, invFun RingOk.element (RingOk.element (D j) * RingOk.element x) c ^ 2)) ≤ .ofReal (1 / 2 ^ 140) := by
  have proxy : Proxy (coefficientsOf ternary) (fun x k => (x k : ℝ)) (1 / 2) := by
    rw [coefficientsOf, ← pi_eq_each]
    exact Proxy1.pi fun l => (Proof.Actual.trit_tilt l).trans_eq (by congr 2; ring)
  let A (c : Fin 5 × Fin 15360) (k : Fin 15360) : ℝ := invFun RingOk.element (RingOk.basis k * RingOk.element (D c.1)) c.2
  have len (x : Coefficients) : ∑ c, (∑ k, A c k * x k) ^ 2 =
      (∑ j, ∑ c, invFun RingOk.element (RingOk.element (D j) * RingOk.element x) c ^ 2 : ℤ) := by
    rw [Fintype.sum_prod_type]; push_cast
    refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
    rw [mul_comm (RingOk.element _), read_ok_mul]; push_cast
    exact congrArg (· ^ 2) (sum_congr rfl fun k _ => mul_comm ..)
  have norm := stretch_real A (ν := 20966400) fun x => by
    have := sum_le_card_nsmul univ _ _ fun j _ => (h j).stretch spread x
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc] at this
    rw [len]; exact_mod_cast this
  have trace : ∑ c, ∑ k, A c k ^ 2 ≤ 16 * 20966400 := by
    have := sum_le_card_nsmul univ _ _ fun j _ => (h j).trace spread
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have := (Int.cast_le (R := ℝ)).2 this
    push_cast at this
    rw [Fintype.sum_prod_type]
    simp only [A]
    linarith
  refine le_trans (mean_mono _ fun x _ => ?_)
    ((length_tail proxy A (by norm_num) norm trace (52000 ^ 2)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [len]
    split_ifs with c
    · exact (ind_neg (not_lt.2 (by exact_mod_cast c))).le
    · exact ind_le_one _
  · exact (mul_le_mul_of_nonneg_right (exp_le_two 167 (by norm_num)) (by norm_num)).trans (by norm_num)
end Products
open Products

theorem tailSquare (spread : SpreadSk) : TailSquare := by
  rw [TailSquare, mean_made]
  refine le_trans (mean_mono _ fun v _ => mean_le _ fun ok _ => mean_le _ fun g _ => mean_le _ fun s _ => ?_)
    (weight_tail.trans (ENNReal.ofReal_le_ofReal (small_le 200 (by norm_num))))
  split_ifs with c
  · have c : ∑ a, ∑ k, v a k ^ 2 ≤ 5100 := by exact_mod_cast c
    have pos : 0 ≤ ∑ a, ∑ k, v a k ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [tested_zero]
    refine (ind_neg (not_not.2 ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _, (square_le spread v).trans_lt ?_⟩)).le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos c 2) (by norm_num)).trans_lt (by norm_num [P'])
  · exact ind_le_one _
theorem tailProduct (spread : SpreadOk) : TailProduct := by
  rw [TailProduct, mean_made]
  refine mean_le _ fun v _ => (mean_comm ..).trans_le (mean_le _ fun g hg => ?_)
  simp only [Made.value, mean_const]
  exact (product_tail spread fun j => sparse_lock (of_each hg j)).trans (ENNReal.ofReal_le_ofReal (small_le 140 (by norm_num)))
end Graupel.Keygen.Whole
