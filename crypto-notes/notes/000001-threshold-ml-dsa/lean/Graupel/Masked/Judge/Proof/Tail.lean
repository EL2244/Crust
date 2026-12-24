import Graupel.Masked.Judge.Statement
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # The normal tail: derivative, limits, inverse and scaling -/
noncomputable section
namespace Graupel.Masked.Judge
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

instance normal_prob (μ s : ℝ) : IsProbabilityMeasure (normal μ s) := by unfold normal; infer_instance

theorem normal_one : normal 0 1 = gaussianReal 0 1 := by
  unfold normal; congr 1; ext; simp

/-- The standard normal density. -/
def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) / √(2 * Real.pi)

theorem phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

theorem phi_eq : phi = gaussianPDFReal 0 1 := by
  funext x; simp [phi, gaussianPDFReal, div_eq_inv_mul]

theorem continuous_phi : Continuous phi := by unfold phi; fun_prop

theorem integrable_phi : Integrable phi := phi_eq ▸ integrable_gaussianPDFReal 0 1

theorem normal_real (s : Set ℝ) : (normal 0 1).real s = ∫ t in s, phi t := by
  rw [normal_one, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg _ _ _), phi_eq]

theorem tail_eq (x : ℝ) : tail x = ∫ t in Ioi x, phi t := normal_real _

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := measureReal_nonneg

theorem tail_le_one (x : ℝ) : tail x ≤ 1 := measureReal_le_one

theorem tail_cdf (x : ℝ) : tail x = 1 - cdf (normal 0 1) x := by
  rw [cdf_eq_real, tail, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem hasDerivAt_tail (x : ℝ) : HasDerivAt tail (-phi x) x := by
  have e : tail = fun x => tail 0 - ∫ t in (0 : ℝ)..x, phi t := funext fun x => by
    rw [tail_cdf, tail_cdf, cdf_eq_real, cdf_eq_real, normal_real, normal_real,
      ← intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn integrable_phi.integrableOn]
    ring
  rw [e]
  exact (continuous_phi.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub _

theorem tail_strictAnti : StrictAnti tail :=
  strictAnti_of_hasDerivAt_neg hasDerivAt_tail fun x => neg_neg_of_pos (phi_pos x)

theorem tail_anti : Antitone tail := tail_strictAnti.antitone

theorem continuous_tail : Continuous tail := continuous_iff_continuousAt.2 fun x => (hasDerivAt_tail x).continuousAt

theorem tail_top : Tendsto tail atTop (𝓝 0) := by
  have := (tendsto_cdf_atTop (normal 0 1)).const_sub 1
  rw [sub_self] at this
  exact this.congr fun x => (tail_cdf x).symm

theorem tail_bot : Tendsto tail atBot (𝓝 1) := by
  have := (tendsto_cdf_atBot (normal 0 1)).const_sub 1
  rw [sub_zero] at this
  exact this.congr fun x => (tail_cdf x).symm

theorem exists_tail {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ x, tail x = ε := by
  obtain ⟨a, ha⟩ := (tail_top.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := (tail_bot.eventually (lt_mem_nhds h1)).exists
  exact intermediate_value_univ a b continuous_tail ⟨ha.le, hb.le⟩

theorem tailInv_tail (x : ℝ) : tailInv (tail x) = x := by
  have : {y | tail y ≤ tail x} = Ici x := by ext y; simp [tail_strictAnti.le_iff_ge]
  rw [tailInv, this, csInf_Ici]

theorem tail_tailInv {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : tail (tailInv ε) = ε := by
  obtain ⟨x, rfl⟩ := exists_tail h0 h1
  rw [tailInv_tail]

theorem inverse_holds : ClaimInverse := ⟨tail_strictAnti, fun _ => tail_tailInv⟩

theorem normal_map (μ s : ℝ) : (normal 0 1).map (fun z => μ + s * z) = normal μ s := by
  have : (fun z : ℝ => μ + s * z) = (fun y => μ + y) ∘ fun z => s * z := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), normal_one, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  unfold normal; congr 1
  · ring
  · ext; simp

theorem normal_Ioi (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) : (normal μ s).real (Ioi x) = tail ((x - μ) / s) := by
  rw [← normal_map, map_measureReal_apply (by fun_prop) measurableSet_Ioi, tail]
  congr 1; ext z
  simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem normal_Ici (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) : (normal μ s).real (Ici x) = tail ((x - μ) / s) := by
  have : NullSingletonClass (normal μ s) :=
    nullSingletonClass_gaussianReal fun h => (pow_pos hs 2).ne' (congrArg NNReal.toReal h)
  rw [← normal_Ioi μ hs, measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]

theorem normal_neg (s : ℝ) : (normal 0 s).map (fun x => -x) = normal 0 s := by
  unfold normal; rw [gaussianReal_map_neg, neg_zero]

theorem normal_abs {s : ℝ} (hs : 0 < s) (c : ℝ) : (normal 0 s).real {x | c ≤ |x|} ≤ 2 * tail (c / s) := by
  have a : {x : ℝ | c ≤ |x|} ⊆ Ici c ∪ (fun x => -x) ⁻¹' Ici c := fun z hz => (le_abs.1 hz : c ≤ z ∨ c ≤ -z)
  have b := (measureReal_mono (μ := normal 0 s) a).trans (measureReal_union_le _ _)
  rw [← map_measureReal_apply (by fun_prop) measurableSet_Ici, normal_neg, normal_Ici 0 hs, sub_zero] at b
  linarith

theorem tail_zero : tail 0 = 1 / 2 := by
  have a : (normal 0 1).real (Iic 0) = tail 0 := by
    have := normal_Ici 0 one_pos 0
    rw [← normal_neg, map_measureReal_apply (by fun_prop) measurableSet_Ici] at this
    simp only [sub_self, div_one] at this
    rw [← this]; congr 1; ext; simp
  have b := tail_cdf 0
  rw [cdf_eq_real, a] at b
  linarith

end Graupel.Masked.Judge
