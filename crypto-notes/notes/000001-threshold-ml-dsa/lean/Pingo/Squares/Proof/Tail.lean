import Pingo.Squares.Statement.Entries
import Common.Tools.Subgaussian
import Adaptive.Proof.Refresh

/-! # The errors of the rounding: Hoeffding's inequality along one direction -/
noncomputable section
namespace Pingo.Squares
open Finset Common Relation Real
open scoped ENNReal RealInnerProductSpace

theorem sum_floor (N : ℕ) (hN : 0 < N) (z : ℤ) : ∑ w ∈ range N, (z + w) / N = z := by
  have hN' : (N : ℤ) ≠ 0 := by omega
  have step : ∀ z : ℤ, ∑ w ∈ range N, (z + 1 + w) / N = ∑ w ∈ range N, (z + w) / N + 1 := fun z => by
    have h1 := sum_range_succ (fun w : ℕ => (z + w) / (N : ℤ)) N
    have h2 := sum_range_succ' (fun w : ℕ => (z + w) / (N : ℤ)) N
    have h3 : (z + N) / (N : ℤ) = z / N + 1 := by simpa using Int.add_mul_ediv_right z 1 hN'
    have h4 : ∑ w ∈ range N, (z + 1 + w) / (N : ℤ) = ∑ w ∈ range N, (z + (w + 1 : ℕ)) / (N : ℤ) :=
      sum_congr rfl fun w _ => by push_cast; ring_nf
    simp only [Nat.cast_zero, add_zero] at h2
    omega
  induction z using Int.induction_on with
  | zero => exact sum_eq_zero fun w hw => Int.ediv_eq_zero_of_lt (by omega) (by have := mem_range.1 hw; omega)
  | succ k ih => rw [step, ih]
  | pred k ih =>
    have := step (-k - 1)
    rw [sub_add_cancel, ih] at this
    omega

variable {N n : ℕ} [NeZero N]

/-- The error of one rounding, less its mean. -/
def err (N : ℕ) (z : ℤ) (w : Fin N) : ℝ := ((z + w.val) / N : ℤ) - z / N

theorem err_mgf (z : ℤ) (t : ℝ) : mean (unif (Fin N)) (fun w => .ofReal (exp (t * err N z w))) ≤ .ofReal (exp (t ^ 2 / 8)) := by
  have hN := NeZero.pos N
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Adaptive.Refresh.mean_unif_ofReal _ fun _ => (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((Adaptive.Refresh.hoeffding (err N z) (a := (z / N : ℤ) - z / N) (W := 1) zero_le_one ?_
    (fun w => ?_) t).trans_eq (by rw [one_pow, mul_one]))
  · unfold err
    rw [sum_sub_distrib, ← Int.cast_sum, Fin.sum_univ_eq_sum_range (fun w : ℕ => (z + w) / (N : ℤ)), sum_floor N hN]
    simp; field_simp; ring
  · have h1 : z / N ≤ (z + w.val) / N := Int.ediv_le_ediv hN' (by omega)
    have h2 : (z + w.val) / N ≤ (z + 1 * N) / N := Int.ediv_le_ediv hN' (by have := w.2; omega)
    rw [Int.add_mul_ediv_right _ _ hN'.ne'] at h2
    have h3 : ((z / N : ℤ) : ℝ) ≤ ((z + w.val) / N : ℤ) := by exact_mod_cast h1
    have h4 : (((z + w.val) / N : ℤ) : ℝ) ≤ (z / N : ℤ) + 1 := by exact_mod_cast h2
    unfold err
    constructor <;> linarith

theorem one_side (z : Fin n → ℤ) (v : Fin n → ℝ) {L τ : ℝ} (hL : 0 ≤ L) (hv : ∑ t, v t ^ 2 = L ^ 2) (hτ : 0 ≤ τ) :
    (unif (Fin n → Fin N)).toOuterMeasure {w | τ * L < ∑ t, v t * err N (z t) (w t)} ≤ .ofReal (exp (-2 * τ ^ 2)) := by
  rcases hL.eq_or_lt with rfl | hL
  · have : ∀ t, v t = 0 := fun t => pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (by simpa using hv) t (mem_univ t))
    simp [this]
  have h := Subgaussian.markov (unif (Fin n → Fin N)) (fun w => ∑ t, v t * err N (z t) (w t)) (t := 4 * τ / L)
    (by positivity) (τ * L)
  rw [← mean_ind]
  refine (mean_mono _ fun w _ => ?_).trans (h.trans ?_)
  · unfold ind; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | exact absurd h2 (not_le.2 h1)
  · have : mean (unif (Fin n → Fin N)) (fun w => .ofReal (exp (4 * τ / L * ∑ t, v t * err N (z t) (w t)))) ≤
        .ofReal (exp (2 * τ ^ 2)) := by
      simp_rw [mul_sum, Subgaussian.ofReal_exp_sum, ← mul_assoc]
      rw [unif_pi, ← Subgaussian.pi_eq_each,
        Subgaussian.mean_pi_prod _ fun t w => ENNReal.ofReal (exp (4 * τ / L * v t * err N (z t) w))]
      refine (prod_le_prod' fun t _ => err_mgf (z t) _).trans_eq ?_
      rw [← Subgaussian.ofReal_exp_sum]
      congr 2
      simp_rw [mul_pow, mul_div_right_comm]
      rw [← mul_sum, hv]; field_simp; ring
    refine (mul_le_mul' le_rfl this).trans_eq ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2; field_simp; ring

theorem figure : ENNReal.ofReal (exp (-2 * 7.47 ^ 2)) ≤ 2⁻¹ ^ 161 := by
  have : exp (-2 * 7.47 ^ 2) ≤ 2⁻¹ ^ 161 := by
    rw [← exp_log (show (0 : ℝ) < 2⁻¹ ^ 161 by positivity), log_pow, log_inv, exp_le_exp]
    have := log_two_lt_d9
    push_cast; linarith
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem half_pow (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) + 2⁻¹ ^ (k + 1) = 2⁻¹ ^ k := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

theorem bias (h : ℤ) : -2⁻¹ ^ 32 < ((h / 2 ^ 35 : ℤ) : ℝ) / 2 ^ 32 - h / 2 ^ 67 ∧ ((h / 2 ^ 35 : ℤ) : ℝ) / 2 ^ 32 - h / 2 ^ 67 ≤ 0 := by
  have h1 : ((2 ^ 35 * (h / 2 ^ 35) : ℤ) : ℝ) ≤ h := by exact_mod_cast (by omega : 2 ^ 35 * (h / 2 ^ 35) ≤ h)
  have h2 : (h : ℝ) < (2 ^ 35 * (h / 2 ^ 35) + 2 ^ 35 : ℤ) := by exact_mod_cast (by omega : h < 2 ^ 35 * (h / 2 ^ 35) + 2 ^ 35)
  rw [Int.cast_add] at h2
  rw [Int.cast_mul] at h1 h2
  generalize ((h / 2 ^ 35 : ℤ) : ℝ) = y at *
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem rounded_eq (hat : Fin 257 → ℤ) (w : Fin 257 → Fin (2 ^ 32)) (t : Fin 257) :
    (rounded hat w t : ℝ) - hat t / 2 ^ 67 =
      err (2 ^ 32) (hat t / 2 ^ 35) (w t) + (((hat t / 2 ^ 35 : ℤ) : ℝ) / 2 ^ 32 - hat t / 2 ^ 67) := by
  unfold err rounded
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]; ring

theorem tail_proof : Tail := by
  intro hat
  refine ⟨fun v => ?_, fun w t => ?_⟩
  · have hv : ∑ t, v t ^ 2 = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm
    have h1 := one_side (N := 2 ^ 32) (fun t => hat t / 2 ^ 35) v (norm_nonneg v) hv (τ := 7.47) (by norm_num)
    have h2 := one_side (N := 2 ^ 32) (fun t => hat t / 2 ^ 35) (fun t => -v t) (norm_nonneg v) (by simpa using hv)
      (τ := 7.47) (by norm_num)
    rw [direction, show rounded hat <$> unif _ = (unif _).map (rounded hat) from rfl, PMF.toOuterMeasure_map_apply,
      ← half_pow 160]
    refine le_trans ?_ (add_le_add (h1.trans figure) (h2.trans figure))
    refine le_trans (MeasureTheory.measure_mono fun w hw => ?_) (MeasureTheory.measure_union_le _ _)
    set b : Glaze.Vec 257 := WithLp.toLp 2 fun t => ((hat t / 2 ^ 35 : ℤ) : ℝ) / 2 ^ 32 - hat t / 2 ^ 67 with hb
    have e : ⟪v, real (rounded hat w) - (2 ^ 67 : ℝ)⁻¹ • real hat⟫ =
        ∑ t, v t * err (2 ^ 32) (hat t / 2 ^ 35) (w t) + ⟪v, b⟫ := by
      simp only [PiLp.inner_apply, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := rounded_eq hat w t
      simp only [real, hb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [inv_mul_eq_div, this]; ring
    have hn : ‖b‖ ≤ √257 / 2 ^ 32 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [EuclideanSpace.real_norm_sq_eq, div_pow, sq_sqrt (by norm_num)]
      refine (sum_le_card_nsmul _ _ ((2⁻¹ ^ 32) ^ 2) fun t _ => ?_).trans_eq (by simp; ring)
      exact sq_le_sq' (bias (hat t)).1.le ((bias (hat t)).2.trans (by positivity))
    have h3 : |⟪v, b⟫| ≤ ‖v‖ * (√257 / 2 ^ 32) :=
      (abs_real_inner_le_norm v b).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg v))
    simp only [Set.mem_preimage, Set.mem_setOf_eq, e, lt_abs] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq, neg_mul, sum_neg_distrib]
    rw [abs_le] at h3
    rcases hw with hw | hw
    · left; linarith
    · right; linarith
  · have h1 := bias (hat t)
    have h2 := (w t).2
    have h3 : 2 ^ 32 * rounded hat w t ≤ hat t / 2 ^ 35 + (2 ^ 32 - 1) := by unfold rounded; omega
    have h4 : hat t / 2 ^ 35 - (2 ^ 32 - 1) ≤ 2 ^ 32 * rounded hat w t := by unfold rounded; omega
    have h5 : (2 : ℝ) ^ 32 * rounded hat w t ≤ (hat t / 2 ^ 35 : ℤ) + (2 ^ 32 - 1) := by exact_mod_cast h3
    have h6 : ((hat t / 2 ^ 35 : ℤ) : ℝ) - (2 ^ 32 - 1) ≤ 2 ^ 32 * rounded hat w t := by exact_mod_cast h4
    generalize ((hat t / 2 ^ 35 : ℤ) : ℝ) = y at *
    rw [abs_lt]
    norm_num at h1 h5 h6 ⊢
    constructor <;> linarith [h1.1, h1.2]

end Pingo.Squares
