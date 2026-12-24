import Graupel.Proof.HeadFourMean
import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real
namespace Four

theorem hat_eq (D : ℤ → ℝ) (k : ℕ) : hat D k = ∑ b ∈ range P4, D b * cis (ang P4 k * b) := rfl
theorem hat_flip (D : ℤ → ℝ) {k : ℕ} (hk : k ≤ P4) : hat D (P4 - k) = (starRingEnd ℂ) (hat D k) := by
  rw [hat_eq, hat_eq, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul, conj_cis, Complex.conj_ofReal, ← Int.cast_natCast (R := ℝ) b, cis_flip tt_pos hk]
theorem hat_zero (D : ℤ → ℝ) : hat D 0 = (∑ b ∈ range P4, D b : ℝ) := by
  rw [hat_eq, Complex.ofReal_sum]
  exact sum_congr rfl fun b _ => by rw [ang, Nat.cast_zero, mul_zero, zero_div, zero_mul, cis_zero, mul_one]
theorem hat_parseval (D : ℤ → ℝ) : ∑ k ∈ range P4, ‖hat D k‖ ^ 2 = P4 * ∑ b ∈ range P4, D b ^ 2 := by
  have h := parseval tt_pos (range P4) (fun b => (b : ℤ)) (fun b => (D b : ℂ)) fun i hi j hj e =>
    (Int.natCast_modEq_iff.1 e).eq_of_lt_of_lt (mem_range.1 hi) (mem_range.1 hj)
  simpa only [Int.cast_natCast, ← hat_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem blur_eq {D : ℤ → ℝ} (hD : ∀ b, D (b + P4) = D b) (a : ℤ) :
    (P4 : ℂ) * blur D a = ∑ k ∈ range P4, hat D k * smoothingTransform (angleOf k) * cis (-(angleOf k * a)) := by
  rw [blur, mean_ofReal, ← mean_mul, mean_congr fun φ => (inversion tt_pos hD (a - smooth φ)).symm, mean_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mean_cis_smooth, ← mean_mul, ← mean_mul']
  refine mean_congr fun φ => ?_
  rw [← hat_eq, mul_assoc, ← cis_add, ← th_eq, Int.cast_sub, mul_sub, neg_sub, sub_eq_add_neg]

variable {ι : Type} (S : Finset ι) (a : ι → ℤ)
def chars (k : ℕ) : ℂ := ∑ i ∈ S, cis (-(angleOf k * a i))
theorem chars_zero : chars S a 0 = #S := by
  rw [chars, sum_congr rfl fun i _ => show _ = (1 : ℂ) by
    rw [angleOf, Nat.cast_zero, mul_zero, zero_div, zero_mul, neg_zero, cis_zero], sum_const, nsmul_one]
theorem chars_flip {k : ℕ} (hk : k ≤ P4) : chars S a (P4 - k) = (starRingEnd ℂ) (chars S a k) := by
  rw [chars, chars, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conj_cis, th_eq, th_eq, ← mul_neg, ← Int.cast_neg, cis_flip tt_pos hk, Int.cast_neg, mul_neg]
theorem chars_le (k : ℕ) : ‖chars S a k‖ ≤ #S :=
  (norm_sum_le _ _).trans (by simp only [norm_cis, sum_const, nsmul_one, le_refl])
theorem chars_parseval (h : ∀ i ∈ S, ∀ j ∈ S, a i ≡ a j [ZMOD P4] → i = j) :
    ∑ k ∈ range P4, ‖chars S a k‖ ^ 2 = P4 * #S := by
  have h := parseval tt_pos S (fun i => -a i) (fun _ => 1) fun i hi j hj e => h i hi j hj (Int.neg_modEq_neg.1 e)
  simpa only [one_mul, Int.cast_neg, mul_neg, ← th_eq, norm_one, one_pow, sum_const, nsmul_one, chars] using h

theorem high_le (D : ℤ → ℝ) (κ : ℝ) (hS : ∀ i ∈ S, ∀ j ∈ S, a i ≡ a j [ZMOD P4] → i = j)
    (hκ : ∀ k, 1770 < k → k + 1770 < P4 → |smoothingTransform (angleOf k)| ≤ κ) :
    |∑ k ∈ Ico (1770 + 1) (P4 - 1770), (hat D k * smoothingTransform (angleOf k) * chars S a k).re| ≤
      κ * √(#S) * √(∑ b ∈ range P4, D b ^ 2) * P4 := by
  have κ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 1771 (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) ≤ P4 := Nat.cast_nonneg _
  calc _ ≤ ∑ k ∈ Ico (1770 + 1) (P4 - 1770), κ * (‖hat D k‖ * ‖chars S a k‖) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => (Complex.abs_re_le_norm _).trans ?_)
        have hk := mem_Ico.1 hk
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_right_comm, mul_comm κ]
        exact mul_le_mul_of_nonneg_left (hκ k hk.1 (Nat.add_lt_of_lt_sub hk.2)) (by positivity)
    _ ≤ κ * ∑ k ∈ range P4, ‖hat D k‖ * ‖chars S a k‖ := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.2 ((mem_Ico.1 hk).2.trans_le (Nat.sub_le _ _))) fun k _ _ => by positivity
    _ ≤ κ * (√(P4 * ∑ b ∈ range P4, D b ^ 2) * √(P4 * #S)) := by
        rw [← hat_parseval, ← chars_parseval S a hS]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) κ0
    _ = _ := by
        rw [sqrt_mul t0, sqrt_mul t0, mul_mul_mul_comm, mul_self_sqrt t0]; ring
end Four
open Graupel.Proof.Head.Four

theorem split : Split := by
  intro D ι S a κ hD hS hκ
  have t0 : (0 : ℝ) < P4 := Nat.cast_pos.2 tt_pos
  have total : P4 * ∑ i ∈ S, blur D (a i) = ∑ k ∈ range P4, (hat D k * smoothingTransform (angleOf k) * chars S a k).re := by
    rw [← Complex.re_sum, ← Complex.ofReal_re (_ * _), Complex.ofReal_mul, Complex.ofReal_sum, mul_sum,
      Complex.ofReal_natCast, sum_congr rfl fun i _ => blur_eq hD (a i), sum_comm]
    simp only [chars, mul_sum]
  rw [band_split (K := 1770) (by norm_num) _ fun k hk => by
    rw [hat_flip D hk, chars_flip S a hk, Rhat_flip hk, ← Complex.conj_ofReal (smoothingTransform _), ← map_mul, ← map_mul,
      Complex.conj_re, Complex.conj_ofReal], Rhat_zero, chars_zero, Complex.ofReal_one, mul_one,
    ← Complex.ofReal_natCast, Complex.re_mul_ofReal] at total
  have high := high_le S a D κ hS hκ
  simp only [chars] at total high
  rw [← mul_le_mul_iff_left₀ t0, ← abs_of_pos t0, ← abs_mul, abs_of_pos t0, sub_mul, div_mul_cancel₀ _ t0.ne',
    mul_comm _ (P4 : ℝ), total, add_sub_cancel_left]
  exact high

theorem meanSquare : MeanSquare := by
  intro b
  let c : Fin 1770 ⊕ Fin 1770 → ℂ := Sum.elim b fun k => (starRingEnd ℂ) (b k)
  let a : Fin 1770 ⊕ Fin 1770 → ℤ := Sum.elim (fun k => k.val + 1) fun k => -(k.val + 1)
  have h := parseval tt_pos univ a c fun i _ j _ e => by
    have d := Int.modEq_iff_dvd.1 e
    rw [tt_eq] at d
    rcases i with i | i <;> rcases j with j | j <;> simp only [a, Sum.elim_inl, Sum.elim_inr] at d <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff] <;> omega
  have e (l : ℕ) : ‖∑ i, c i * cis (ang P4 l * a i)‖ ^ 2 = 4 * (∑ k, (b k * cis (angleOf (k.val + 1) * l)).re) ^ 2 := by
    have e1 (k : Fin 1770) : ang P4 l * ((k.val + 1 : ℤ) : ℝ) = angleOf (k.val + 1) * l := by
      rw [ang, angleOf]; push_cast; ring
    simp only [Fintype.sum_sum_type, c, a, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, mul_neg, e1, ← conj_cis, ← map_mul]
    rw [← map_sum, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.re_sum]; ring
  rw [sum_congr rfl fun l _ => e l, ← mul_sum] at h
  simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, Complex.norm_conj] at h
  rw [Fin.sum_univ_eq_sum_range (fun l => (∑ k, (b k * cis (angleOf (k.val + 1) * l)).re) ^ 2) P4]
  linear_combination h / 4
end Graupel.Proof.Head
