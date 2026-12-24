import Refine.GlazeNamed.Proof.Tables.Curve
import Glaze.Centred.Game.Proof.Premises.Shells
/-! # The tails of the normal law and of the chi law -/
noncomputable section
namespace Refine.Glaze.Tb
open Real Set MeasureTheory ProbabilityTheory Filter Topology _root_.Glaze
open _root_.Pingo.Scores.Proof (chiTotal chiTotal_pos tail_eq continuous_chiDensity)

variable {radial : Bool} {N : ℝ}
theorem dens_pos (hN : 0 < N) {x : ℝ} (h : 0 < x) : 0 < dens radial N x := by unfold dens; positivity
/-- From 17 on, an upper tail is at most the density. -/
theorem upper_le (hN : 0 < N) {Q} (t : Tail radial 1 N Q) (lim : Tendsto Q atTop (𝓝 0)) {z : ℝ} (h : 17 ≤ z) : Q z ≤ dens radial N z := by
  have d (x) (hx : x ∈ Ici z) : HasDerivAt (fun x => Q x - dens radial N x)
      (dens radial N x * (x - (if radial then 256 / x else 0) - 1)) x := by
    have : 0 < x := by linarith [mem_Ici.1 hx]
    exact ((t x fun _ => this).fun_sub (dens_der fun _ => this.ne')).congr_deriv (by push_cast; ring)
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) fun x hx => by
      have a : 17 ≤ x := h.trans (interior_subset hx)
      have b : 256 / x ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith
      refine mul_nonneg (dens_pos hN (by linarith)).le ?_
      split <;> linarith
  refine sub_nonpos.1 (ge_of_tendsto lim ((eventually_ge_atTop z).mono fun x hx => (m (mem_Ici.2 le_rfl) hx hx).trans ?_))
  linarith [dens_pos (radial := radial) hN (show 0 < x by linarith)]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
theorem below_mono : Monotone fun z => μ.real (Iic z) := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)
theorem below_lim : Tendsto (fun z => 1 - μ.real (Iic z)) atTop (𝓝 0) := by
  have := (tendsto_cdf_atTop μ).const_sub 1
  simpa only [cdf_eq_real, sub_self] using this
theorem below_le (z : ℝ) : 0 ≤ 1 - μ.real (Iic z) := sub_nonneg.2 measureReal_le_one

theorem normal_zero : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
  have a : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext; simp
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have b := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, measureReal_congr Ioi_ae_eq_Ici] at b
  linarith
theorem normal_tail : Tail false 1 √(2 * π) fun z => 1 - (gaussianReal 0 1).real (Iic z) := by
  have e : gaussianPDFReal 0 1 = dens false √(2 * π) := by funext x; simp [gaussianPDFReal, dens]; ring
  have c : Continuous (dens false √(2 * π)) := by unfold dens; fun_prop
  have i := e ▸ integrable_gaussianPDFReal 0 1
  have v (z) : (gaussianReal 0 1).real (Iic z) = ∫ x in Iic z, dens false √(2 * π) x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, e,
      ENNReal.toReal_ofReal (integral_nonneg fun x => e ▸ gaussianPDFReal_nonneg 0 1 x)]
  intro z _
  have : (fun z => 1 - (gaussianReal 0 1).real (Iic z)) = fun z => 1 - (∫ x in Iic 0, dens false √(2 * π) x) - ∫ x in (0 : ℝ)..z, dens false √(2 * π) x := by
    funext z; rw [v, ← intervalIntegral.integral_Iic_sub_Iic i.integrableOn i.integrableOn]; ring
  rw [this]
  exact ((c.integral_hasStrictDerivAt 0 z).hasDerivAt.const_sub _).congr_deriv (by simp)

theorem chi_dens : chiDensity 257 = fun x => dens true (chiTotal 257) x * chiTotal 257 := by
  funext x; rw [dens, div_mul_cancel₀ _ (chiTotal_pos (by norm_num)).ne']; rfl
theorem chi_below {r : ℝ} (h : 0 ≤ r) : (chiLaw 257).real (Iic r) = ∫ x in (0 : ℝ)..r, dens true (chiTotal 257) x := by
  rw [Game.Prem.chi_Iic, tail_eq (by norm_num) h, chi_dens, intervalIntegral.integral_mul_const,
    mul_div_cancel_right₀ _ (chiTotal_pos (by norm_num)).ne', sub_sub_cancel]
theorem chi_low : Tail true (-1) (chiTotal 257) fun r => (chiLaw 257).real (Iic r) := by
  have c : Continuous (dens true (chiTotal 257)) := by unfold dens; fun_prop
  intro z hz
  refine ((c.integral_hasStrictDerivAt 0 z).hasDerivAt.congr_of_eventuallyEq ((lt_mem_nhds (hz rfl)).mono fun x hx => chi_below hx.le)).congr_deriv (by simp)
theorem chi_high : Tail true 1 (chiTotal 257) fun r => 1 - (chiLaw 257).real (Iic r) := fun z hz =>
  ((chi_low z hz).const_sub 1).congr_deriv (by simp)
/-- Up to 16 the density rises. -/
theorem chi_small {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 16) : (chiLaw 257).real (Iic r) ≤ 32 * dens true (chiTotal 257) r := by
  have N := chiTotal_pos (n := 257) (by norm_num)
  have c : Continuous (dens true (chiTotal 257)) := by unfold dens; fun_prop
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) c.continuousOn
    (fun x hx => (dens_der fun _ => (by rwa [interior_Icc] at hx : x ∈ Ioo 0 r).1.ne').hasDerivWithinAt) fun x hx => by
      have a : x ∈ Ioo 0 r := by rwa [interior_Icc] at hx
      refine mul_nonneg (dens_pos N a.1).le ?_
      rw [if_pos rfl, sub_nonneg, le_div_iff₀ a.1]; nlinarith [a.1, a.2]
  have p : 0 ≤ dens true (chiTotal 257) r := by unfold dens; positivity
  rw [chi_below h0]
  refine (intervalIntegral.integral_mono_on h0 (c.intervalIntegrable _ _) intervalIntegrable_const
    fun x hx => m hx (right_mem_Icc.2 h0) hx.2).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith

end Refine.Glaze.Tb
