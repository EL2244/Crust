import Ml87.Glaze.Centred.Game.Proof.Figures.Plan
import Ml87.Glaze.Centred.Game.Proof.Premises.Marginal
-- A copy of `Glaze.Centred.Game.Proof.Figures.Sphere` at the constants of ML-DSA-87.
/-! # One coordinate of a uniform direction: density and moments -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat

/-- `∫₀¹ tᵏ (1 - t²)ⁿ dt`. -/
def betaInt (k n : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ k * (1 - t ^ 2) ^ n

theorem betaInt_step (k n : ℕ) : betaInt (k + 2) n = betaInt k n * (k + 1) / (k + 2 * n + 3) := by
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k + 1) * (1 - t ^ 2) ^ (n + 1))
      ((k + 1) * (t ^ k * (1 - t ^ 2) ^ n) - (k + 2 * n + 3) * (t ^ (k + 2) * (1 - t ^ 2) ^ n)) t := by
    refine ((hasDerivAt_pow (k + 1) t).mul (((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  rw [eq_div_iff (by positivity), betaInt, betaInt]
  simp only [one_pow, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero, zero_mul] at this
  linarith

theorem betaInt_succ (k n : ℕ) : betaInt k (n + 1) = betaInt k n - betaInt (k + 2) n := by
  rw [betaInt, betaInt, betaInt,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1; funext t; ring

theorem betaInt_zero (n : ℕ) : betaInt 0 n = 2 ^ n * n ! / (2 * n + 1)‼ := by
  induction n with
  | zero => simp [betaInt]
  | succ n ih =>
    have : (0 : ℝ) < (2 * n + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    rw [betaInt_succ, betaInt_step, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    push_cast; field_simp; ring

/-- `∫ₐ¹ t (1 - t²)ⁿ dt`. -/
theorem integral_cap (a : ℝ) (n : ℕ) : ∫ t in a..1, t * (1 - t ^ 2) ^ n = (1 - a ^ 2) ^ (n + 1) / (2 * n + 2) := by
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => -((1 - t ^ 2) ^ (n + 1) / (2 * n + 2))) (t * (1 - t ^ 2) ^ n) t := by
    refine ((((hasDerivAt_pow 2 t).const_sub 1).pow (n + 1)).div_const _).neg.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The constant of the density. -/
def dens : ℝ := (255‼ : ℕ) / (2 ^ 128 * (127 ! : ℕ))

theorem dens_pos : 0 < dens := by
  have := Nat.doubleFactorial_pos 255
  unfold dens; positivity

theorem dens_mul : dens * betaInt 0 127 = 1 / 2 := by
  have : (0 : ℝ) < (255‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have : (0 : ℝ) < (127 ! : ℕ) := by positivity
  rw [betaInt_zero, dens, show 2 * 127 + 1 = 255 from rfl]
  generalize ((255‼ : ℕ) : ℝ) = a at *
  generalize ((127 ! : ℕ) : ℝ) = b at *
  field_simp

/-- One coordinate of a uniform unit vector of `ℝ²⁵⁷` has the density `dens (1 - t²)¹²⁷` on `[-1, 1]`. -/
theorem projLaw_eq : projLaw 256 1 =
    (volume.restrict (Set.Icc (-1) 1)).withDensity fun t => .ofReal (dens * (1 - t ^ 2) ^ 127) := by
  obtain ⟨c, c0, -, h⟩ := Prem.marginal
  have one := h (fun _ => 1) measurable_const
  have := sphereLaw_prob (n := 257) (by norm_num)
  simp only [lintegral_const, measure_univ, mul_one] at one
  rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => mul_nonneg c0.le (pow_nonneg (by nlinarith [ht.1, ht.2]) _)),
    eq_comm, ENNReal.ofReal_eq_one, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)] at one
  have neg := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun t : ℝ => (1 - t ^ 2) ^ 127
  simp only [neg_zero, even_two, Even.neg_pow] at neg
  have b : betaInt 0 127 = ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ 127 := by simp only [betaInt, pow_zero, one_mul]
  rw [← neg, ← b] at one
  have e : c = dens := by
    have := dens_mul
    have : betaInt 0 127 ≠ 0 := fun z => by rw [z] at this; norm_num at this
    exact mul_right_cancel₀ this (by linarith)
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, projLaw, Measure.map_apply (by fun_prop) hS,
    ← lintegral_indicator_one ((by fun_prop : Measurable fun u : Vec (256 + 1) => (1 : ℝ) * u 0) hS), ← e]
  refine Eq.trans (lintegral_congr fun u => ?_) ((h (S.indicator 1) (measurable_one.indicator hS)).trans (lintegral_congr fun t => ?_))
  · simp [Set.indicator]
  · by_cases m : t ∈ S <;> simp [m]

theorem setIntegral_projLaw (f : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ u in S, f u ∂projLaw 256 1 = ∫ t in S ∩ Set.Icc (-1) 1, dens * (1 - t ^ 2) ^ 127 * f t := by
  rw [projLaw_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS,
    Measure.restrict_restrict hS]
  refine setIntegral_congr_fun (hS.inter measurableSet_Icc) fun t ht => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg dens_pos.le (pow_nonneg (by nlinarith [ht.2.1, ht.2.2]) _))]

theorem halfMoment_eq : ∀ k : ℕ, (halfMoment k : ℝ) = dens * betaInt k 127
  | 0 => by rw [dens_mul, halfMoment]; norm_num
  | 1 => by
    have := integral_cap 0 127
    have b : (0 : ℝ) < (127 ! : ℕ) := by positivity
    simp only [betaInt, pow_one]
    rw [this, halfMoment, dens, Nat.factorial_succ 127]
    push_cast
    generalize ((255‼ : ℕ) : ℝ) = a at *
    generalize ((127 ! : ℕ) : ℝ) = b at *
    field_simp; norm_num
  | k + 2 => by
    rw [betaInt_step, halfMoment]
    push_cast
    rw [halfMoment_eq k]; ring

theorem halfMoments : HalfMoments := fun k => by
  rw [setIntegral_projLaw _ measurableSet_Ioi, halfMoment_eq, betaInt, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,
    show Set.Ioi (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ioc 0 1 from Set.ext fun t => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩]
  congr 1; funext t; ring

end Glaze.Game.Qty
