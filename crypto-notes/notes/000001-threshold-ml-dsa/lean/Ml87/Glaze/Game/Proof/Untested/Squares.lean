import Ml87.Glaze.Game.Proof.Untested.Roots
import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.Subgaussian
-- A copy of `Glaze.Game.Proof.Untested.Squares` at the constants of ML-DSA-87.
/-! # Least squares on many noisy answers -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian Function Classical JointTest Real Matrix
open Finset hiding image pi
open scoped ENNReal
namespace Squares
theorem rows_dev : ∀ ρ ∈ rows, 0 < ρ.T' ∧ ρ.dev₁ ^ 2 ≤ 2205000000 * ρ.T' := by decide +kernel
theorem dev_le {ρ : Row} (h : ρ ∈ rows) : ρ.dev.1 ^ 2 ≤ 2205000000 := by
  obtain ⟨t, d⟩ := rows_dev ρ h
  have t : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 t
  rw [Row.dev, sq_sqrt (by positivity), div_le_iff₀ t]
  exact_mod_cast d
theorem factor_le {n : ℕ} (h : n ≤ 2 ^ 64) : (1 + 2⁻¹ ^ 108 : ℝ) ^ n ≤ exp (2⁻¹ ^ 44) := by
  refine (pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp (2⁻¹ ^ 108))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  nlinarith

variable {ρ : Row} {A : Mat} {n : ℕ} (h : CosetMgf) (row : ρ ∈ rows) (smooth : Smooth A) (few : n ≤ 2 ^ 64) (t : Fin n → Common.Vec 8 Fq)
include h row smooth few
/-- The upper tail of a linear form in independent nonces on cosets. -/
theorem tail_one (v : Fin n → Common.Vec 7 ℝ) {S l T : ℝ} (hS : ∑ b, ∑ i, v b i ^ 2 ≤ S) (hl : 0 ≤ l) :
    mean (pi fun b => coset ρ A 0 (t b)) (fun y => ind (T ≤ ∑ b, ∑ i, v b i * (y b).1 i)) ≤
      .ofReal (exp (2⁻¹ ^ 44 + 2205000000 * (l ^ 2 * S) / 2 - l * T)) := by
  refine Gauss.chernoff _ (fun y : Fin n → Pair => ∑ b, ∑ i, v b i * (y b).1 i) hl ?_
  have e (y : Fin n → Pair) : ENNReal.ofReal (exp (l * ∑ b, ∑ i, v b i * (y b).1 i)) =
      ∏ b, ENNReal.ofReal (exp (∑ i, (l • v b) i * (y b).1 i)) := by
    rw [← ofReal_exp_sum, mul_sum]
    simp only [mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [e]
  rw [mean_pi_prod (fun b => coset ρ A 0 (t b)) fun b y => ENNReal.ofReal (exp (∑ i, (l • v b) i * y.1 i))]
  refine (prod_le_prod' fun b _ => (h ρ row A smooth (t b)).2 (l • v b)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum, exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (factor_le few) (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, ← sum_div]
  have a : 0 ≤ ∑ b, ∑ i, v b i ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul (dev_le row) (mul_le_mul_of_nonneg_left hS (sq_nonneg l))
    (mul_nonneg (sq_nonneg l) a) (by norm_num)) two_pos.le
/-- Both tails. -/
theorem tail_two (v : Fin n → Common.Vec 7 ℝ) {S l T : ℝ} (hS : ∑ b, ∑ i, v b i ^ 2 ≤ S) (hl : 0 ≤ l) :
    mean (pi fun b => coset ρ A 0 (t b)) (fun y => ind (T ≤ |∑ b, ∑ i, v b i * (y b).1 i|)) ≤
      .ofReal (2 * exp (2⁻¹ ^ 44 + 2205000000 * (l ^ 2 * S) / 2 - l * T)) := by
  have h1 := tail_one h row smooth few t v hS hl (T := T)
  have h2 := tail_one h row smooth few t (-v) (by simpa using hS) hl (T := T)
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add h1 h2))
  simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib] using le_abs.1 hx
/-- No nonce comes near half of the modulus. -/
theorem wraps : mean (pi fun b => coset ρ A 0 (t b)) (fun y => ind (∃ b, 2584576 < size (y b).1)) ≤ .ofReal (2⁻¹ ^ 100) := by
  have one (x : Fin n × Fin (7 * 256)) := tail_two h row smooth few t (Pi.single x.1 (Pi.single x.2 1)) (S := 1) (l := 1 / 2000) (T := 2584576)
    (by rw [sum_eq_single x.1 (fun b _ ne => by simp [ne]) (by simp), sum_eq_single x.2 (fun b _ ne => by simp [ne]) (by simp)]; simp)
    (by norm_num)
  refine le_trans (mean_ind_mono _ ?_) ((mean_ind_exists_le univ _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => one x).trans ?_))
  · rintro y - ⟨b, big⟩
    obtain ⟨i, hi⟩ := not_forall.1 (mt size_le_iff_abs.2 (not_le.2 big))
    refine ⟨(b, i), mem_univ _, ?_⟩
    rw [sum_eq_single b (fun b _ ne => by simp [ne]) (by simp), sum_eq_single i (fun b _ ne => by simp [ne]) (by simp)]
    simp only [Pi.single_eq_same, one_mul]
    exact_mod_cast (not_le.1 hi).le
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : exp (2⁻¹ ^ 44 + 2205000000 * ((1 / 2000) ^ 2 * 1) / 2 - 1 / 2000 * 2584576) ≤ 2⁻¹ ^ 200 := by
      refine (exp_le_exp.2 (show _ ≤ (200 : ℕ) * (-1 : ℝ) by norm_num)).trans ?_
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) _
    have b : ((n * (7 * 256) : ℕ) : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : n * (7 * 256) ≤ 2 ^ 75)
    calc _ ≤ (2 : ℝ) ^ 75 * (2 * 2⁻¹ ^ 200) := by gcongr
      _ ≤ _ := by norm_num
/-- No error of least squares reaches one half. -/
theorem errs (o : Fin n → Option Chal) (wide : ∀ j, 2 ^ 40 ≤ ∑ b, (o b).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2) :
    mean (pi fun b => coset ρ A 0 (t b)) (fun y => ind (∃ i : Fin (7 * 256),
      1 / 2 ≤ |((gram fun b => mat (o b))⁻¹ *ᵥ ∑ b, (mat (o b))ᵀ *ᵥ slice (y b).1 i.divNat) i.modNat|)) ≤ .ofReal (0.95 * 2⁻¹ ^ 63) := by
  have one (i : Fin (7 * 256)) : mean (pi fun b => coset ρ A 0 (t b)) (fun y =>
      ind (1 / 2 ≤ |((gram fun b => mat (o b))⁻¹ *ᵥ ∑ b, (mat (o b))ᵀ *ᵥ slice (y b).1 i.divNat) i.modNat|)) ≤
      .ofReal (2 * exp (2⁻¹ ^ 44 + 2205000000 * (200 ^ 2 * (2 ^ 40)⁻¹) / 2 - 200 * (1 / 2))) := by
    obtain ⟨u, len, form⟩ := error_form (by positivity) (low_of_roots o wide) i.modNat
    let v (b : Fin n) : Common.Vec 7 ℝ := fun j => if j.divNat = i.divNat then (mat (o b) *ᵥ u) j.modNat else 0
    have sums (b : Fin n) (f : ℝ → Fin (7 * 256) → ℝ) (f0 : ∀ j, f 0 j = 0) :
        ∑ j, f (v b j) j = ∑ k, f ((mat (o b) *ᵥ u) k) (finProdFinEquiv (i.divNat, k)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single i.divNat (fun p _ ne => ?_) (by simp)]
      · simp only [v, Negacyclic.divNat_pair, Negacyclic.modNat_pair, if_true]
      · simp only [v, Negacyclic.divNat_pair, if_neg ne, f0, sum_const_zero]
    refine le_of_eq_of_le (congrArg _ (funext fun y => ?_)) (tail_two h row smooth few t v
      (le_of_eq_of_le (sum_congr rfl fun b _ => sums b (fun a _ => a ^ 2) (by simp)) len) (by norm_num))
    rw [form, sum_congr rfl fun b _ => sums b (fun a j => a * (y b).1 j) (by simp)]
    rfl
  refine (mean_ind_mono _ fun y _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans
    ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => one i).trans ?_))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : exp (2⁻¹ ^ 44 + 2205000000 * (200 ^ 2 * (2 ^ 40)⁻¹) / 2 - 200 * (1 / 2)) ≤ 0.3678794412 ^ 59 * (1 / 1.8) := by
    refine (exp_le_exp.2 (show _ ≤ (59 : ℕ) * (-1 : ℝ) + -0.8 by norm_num)).trans ?_
    rw [exp_add, exp_nat_mul, exp_neg 0.8, one_div]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le _)
      (inv_anti₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp _))) (by positivity) (by positivity)
  calc _ ≤ ((7 * 256 : ℕ) : ℝ) * (2 * (0.3678794412 ^ 59 * (1 / 1.8))) := by gcongr
    _ ≤ _ := by norm_num
end Squares
open Squares

theorem centredSolves (h : CosetMgf) : CentredSolves := by
  intro ρ row A smooth pick fit s small n few
  simp only [centred₀, ← pi_eq_each, pi_bind, mean_bind]
  refine mean_le _ fun t _ => ?_
  have im (y) (hy : y ∈ (pi fun b => coset ρ A 0 (t b)).support) (b) : image A (y b) = t b :=
    (h ρ row A smooth (t b)).1 _ (prod_ne_zero_iff.1 (show ∏ b, coset ρ A 0 (t b) (y b) ≠ 0 from hy) b (mem_univ b))
  have energy (y) (hy : y ∈ (pi fun b => coset ρ A 0 (t b)).support) (v : Varied ((List.ofFn y).filterMap (heardAt A pick s))) (j) :
      2 ^ 40 ≤ ∑ b, (pick (t b)).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2 := by
    refine (v j).trans_eq ((sum_filterMap ..).trans (sum_congr rfl fun b _ => ?_))
    rw [heardAt, im y hy]
    cases pick (t b) <;> rfl
  by_cases wide : ∀ j, 2 ^ 40 ≤ ∑ b, (pick (t b)).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2
  swap
  · exact (mean_le _ fun y hy => (ind_neg fun e => wide (energy y hy e.1)).le).trans zero_le
  refine (mean_ind_mono _ fun y hy e => ?_).trans ((mean_ind_or_le _ _ _).trans
    ((add_le_add (wraps h row smooth few t) (errs h row smooth few t _ wide)).trans ?_))
  · by_contra no
    obtain ⟨a, b⟩ := not_or.1 no
    have same : (fun b => mat (pick (image A (y b)))) = fun b => mat (pick (t b)) := funext fun b => by rw [im y hy]
    refine e.2 (funext fun i => (leastSquares_eq y (fun y => pick (image A y)) (·.1) s (fun b c hc => ?_)
      (same ▸ gram_unit (by positivity) (low_of_roots _ wide)) i).trans ?_)
    · have := not_lt.1 (not_exists.1 a b)
      have := size_scale_le (fit_abs (fit _ c hc)) s
      exact (size_add_le ..).trans (by simp only [q]; omega)
    · have := abs_lt.1 (not_le.1 (not_exists.1 b i))
      simp only [im y hy]
      rw [round_eq_zero_iff.2 ⟨this.1.le, this.2⟩, add_zero]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Untested.Proof
