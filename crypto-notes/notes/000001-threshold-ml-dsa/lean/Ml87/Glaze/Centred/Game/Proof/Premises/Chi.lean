import Ml87.Glaze.Centred.Game.Proof.Premises.Defs
import Ml87.Glaze.Pingo.Scores.Proof.Shells
-- A copy of `Glaze.Centred.Game.Proof.Premises.Chi` at the constants of ML-DSA-87.
/-! # The chi distribution: scaling, tails and the length of a normal vector -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

/-- The normaliser of the chi density, after a change of scale. -/
theorem chi_scale (k : ℕ) {a : ℝ} (ha : 0 < a) : ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r ^ k * exp (-(a * r) ^ 2 / 2)) =
    .ofReal (a⁻¹ ^ (k + 1)) * ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity (k + 1) r) := by
  have i : 0 < a⁻¹ := inv_pos.2 ha
  have e : (fun x => a⁻¹ * x) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by rw [Set.image_mul_left_Ioi i, mul_zero]
  have := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => a⁻¹ * x) (f' := fun _ => a⁻¹) (s := Set.Ioi 0)
    measurableSet_Ioi (fun x _ => by simpa using ((hasDerivAt_id x).const_mul a⁻¹).hasDerivWithinAt)
    (mul_right_injective₀ i.ne').injOn fun r => ENNReal.ofReal (r ^ k * exp (-(a * r) ^ 2 / 2))
  rw [e] at this
  rw [this, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), abs_of_pos i, mul_inv_cancel_left₀ ha.ne',
    chiDensity, Nat.add_sub_cancel]
  congr 1; ring

theorem lintegral_chi (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ r, F r ∂chiLaw n =
    (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r))⁻¹ * ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r) * F r := by
  rw [chiLaw, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    (Pingo.Scores.Proof.continuous_chiDensity n).measurable.ennreal_ofReal hF]
  rfl

/-- The moment generating function of the squared length. -/
theorem chi_moment (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r, ENNReal.ofReal (exp ((1 - a ^ 2) * r ^ 2 / 2)) ∂chiLaw (k + 1) = .ofReal (a⁻¹ ^ (k + 1)) := by
  obtain ⟨-, -, h0, h1⟩ := polar_norms (n := k + 1) k.succ_pos
  rw [lintegral_chi _ (by fun_prop), setLIntegral_congr_fun
    (f := fun r => ENNReal.ofReal (chiDensity (k + 1) r) * ENNReal.ofReal (exp ((1 - a ^ 2) * r ^ 2 / 2))) (g := fun r => .ofReal (r ^ k * exp (-(a * r) ^ 2 / 2)))
    measurableSet_Ioi fun r hr => ?_, chi_scale k ha, mul_left_comm, ENNReal.inv_mul_cancel h0 h1, mul_one]
  have : 0 < r := hr
  dsimp only
  rw [chiDensity, ← ENNReal.ofReal_mul (by positivity), Nat.add_sub_cancel, mul_assoc, ← exp_add]
  congr 3; ring

/-- Chernoff's inequality. -/
theorem chi_tail (k : ℕ) {a c : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ r ∈ S, 0 < r → c ≤ (1 - a ^ 2) * r ^ 2 / 2) : chiLaw (k + 1) S ≤ .ofReal (exp (-c) * a⁻¹ ^ (k + 1)) := by
  rw [ENNReal.ofReal_mul (exp_pos _).le, ← chi_moment k ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator_one hS]
  refine lintegral_mono_ae ((Pingo.Scores.Proof.chi_ae_pos _).mono fun r hr => ?_)
  by_cases m : r ∈ S
  · rw [Set.indicator_of_mem m, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Pi.one_apply, ENNReal.one_le_ofReal]
    exact one_le_exp (by linarith [h r m hr])
  · rw [Set.indicator_of_notMem m]; exact zero_le

theorem chi_nullSingleton (n : ℕ) : NullSingletonClass (chiLaw n) := ⟨fun x => by
  rw [chiLaw, Measure.smul_apply, withDensity_absolutelyContinuous _ _ (measure_singleton x), smul_zero]⟩

/-- The length of a standard normal vector has the chi distribution. -/
theorem lintegral_norm {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F ‖x‖ ∂stdGaussian (Vec n) = ∫⁻ r, F r ∂chiLaw n := by
  haveI := chiLaw_prob hn; haveI := sphereLaw_prob hn
  rw [← polar n hn, lintegral_map (by fun_prop) (by fun_prop), ← (measurePreserving_fst (ν := sphereLaw n)).lintegral_comp hF]
  refine lintegral_congr_ae ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (Pingo.Scores.Proof.chi_ae_pos n),
    measurePreserving_snd.quasiMeasurePreserving.ae (sphereLaw_ae_norm n)] with x h1 h2
  rw [norm_smul, h2, mul_one, Real.norm_of_nonneg h1.le]

end Glaze.Game.Prem
