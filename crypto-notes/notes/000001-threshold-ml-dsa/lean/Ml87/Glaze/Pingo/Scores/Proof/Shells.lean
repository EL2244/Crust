import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Proof.Sphere
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Pingo.Scores.Proof.Shells`, cut to what is used here, with no constant changed.
/-! # The chi distribution and the latent -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Finset Glaze
open Common hiding Vec
open scoped ENNReal

/-! ## The chi distribution -/
variable {n : ℕ}

/-- The normaliser of the chi density. -/
def chiTotal (n : ℕ) : ℝ := (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)).toReal

theorem chiTotal_pos (hn : 0 < n) : 0 < chiTotal n :=
  ENNReal.toReal_pos (polar_norms hn).2.2.1 (polar_norms hn).2.2.2
theorem continuous_chiDensity (n : ℕ) : Continuous (chiDensity n) := by unfold chiDensity; fun_prop
theorem chi_Iic_zero (n : ℕ) : chiLaw n (Set.Iic 0) = 0 := by
  rw [chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi, Set.Ioc_self]; simp

theorem chi_Ioc (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (chiLaw n).real (Set.Ioc a b) = (∫ x in a..b, chiDensity n x) / chiTotal n := by
  have p : ∀ x ∈ Set.Ioc a b, 0 ≤ chiDensity n x := fun x hx =>
    mul_nonneg (pow_nonneg (ha.trans hx.1.le) _) (Real.exp_pos _).le
  rw [measureReal_def, chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha)),
    ← ofReal_integral_eq_lintegral_ofReal ((continuous_chiDensity n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc p), smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc p), intervalIntegral.integral_of_le h, chiTotal, div_eq_inv_mul]

theorem tail_sub (hn : 0 < n) {a b : ℝ} (h : a ≤ b) : tail n a - tail n b = (chiLaw n).real (Set.Ioc a b) := by
  haveI := chiLaw_prob hn
  rw [tail, tail, ← Set.Ioc_union_Ioi_eq_Ioi h, measureReal_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]; ring

theorem tail_zero (hn : 0 < n) : tail n 0 = 1 := by
  haveI := chiLaw_prob hn
  rw [tail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, chi_Iic_zero]; simp

theorem tail_eq (hn : 0 < n) {r : ℝ} (h : 0 ≤ r) : tail n r = 1 - (∫ x in (0 : ℝ)..r, chiDensity n x) / chiTotal n := by
  rw [← chi_Ioc hn le_rfl h, ← tail_sub hn h, tail_zero hn]; ring

theorem tail_anti (hn : 0 < n) : Antitone (tail n) := fun a b h => by
  have := tail_sub hn h; have := measureReal_nonneg (μ := chiLaw n) (s := Set.Ioc a b); linarith

theorem tail_lt (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : tail n b < tail n a := by
  have := tail_sub hn h.le
  rw [chi_Ioc hn ha h.le] at this
  have := div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_chiDensity n).intervalIntegrable a b)
    (fun x hx => mul_pos (pow_pos (ha.trans_lt hx.1) _) (Real.exp_pos _)) h) (chiTotal_pos hn)
  linarith

theorem exists_radius (hn : 0 < n) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : ∃ r, 0 ≤ r ∧ tail n r = t := by
  haveI := chiLaw_prob hn
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 ≤ b ∧ tail n b ≤ t := by
    have l := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop (chiLaw n))
    rw [measure_univ, ENNReal.toReal_one] at l
    obtain ⟨b, hb, b0⟩ := ((l.eventually (lt_mem_nhds (sub_lt_self 1 h0))).and (Filter.eventually_ge_atTop 0)).exists
    refine ⟨b, b0, ?_⟩
    rw [tail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    exact sub_le_comm.1 (le_of_lt hb)
  have c : ContinuousOn (tail n) (Set.Icc 0 b) :=
    (continuous_const.sub ((intervalIntegral.continuous_primitive
      (fun a b => (continuous_chiDensity n).intervalIntegrable a b) 0).div_const _)).continuousOn.congr
      fun r hr => tail_eq hn hr.1
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' b0 c ⟨hb, h1.trans_eq (tail_zero hn).symm⟩
  exact ⟨r, hr.1, e⟩

theorem chi_ae_pos (n : ℕ) : ∀ᵐ r ∂chiLaw n, 0 < r := by
  rw [ae_iff]; simp only [not_lt]; exact chi_Iic_zero n

/-! ## The latent -/

/-- The latent for a radius from `ν`. -/
def spread (O : Vec n ≃ₗᵢ[ℝ] Vec n) (ν : Measure ℝ) : Measure (Vec n) := (ν.prod (sphereLaw n)).map fun x => x.1 • O x.2

theorem measurable_spread (O : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable fun x : ℝ × Vec n => x.1 • O x.2 := by fun_prop

theorem spread_apply (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (ν : Measure ℝ) {s : Set (Vec n)} (hs : MeasurableSet s) :
    spread O ν s = ∫⁻ r, sphereLaw n {u | r • O u ∈ s} ∂ν := by
  haveI := sphereLaw_prob hn
  rw [spread, Measure.map_apply (measurable_spread O) hs, Measure.prod_apply (measurable_spread O hs)]; rfl

theorem spread_le (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) {c : ℝ≥0∞} {ν ν' : Measure ℝ} (h : ν ≤ c • ν') :
    spread O ν ≤ c • spread O ν' := Measure.le_iff.2 fun s hs => by
  rw [Measure.smul_apply, spread_apply hn O _ hs, spread_apply hn O _ hs, ← lintegral_smul_measure]
  exact lintegral_mono' h le_rfl

end Pingo.Scores.Proof
