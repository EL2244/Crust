import Ml87.Glaze.Centred.Game.Proof.Fixed.Exact
import Ml87.Glaze.Centred.Game.Proof.Fixed.RadiusLevel
import Ml87.Glaze.Centred.Game.Witness.Fits
import Ml87.Glaze.Centred.JointTest.Witness.Nonce
-- A copy of `Glaze.Centred.Game.Witness.Fixed` at the constants of ML-DSA-87.
/-! # Control: draws with the radius zero are not near the exact ones -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Fixed Prem
open scoped ENNReal

theorem zeroRadiusFar : ZeroRadiusFar := by
  intro ρ row R D ε d lt zero near
  obtain ⟨A, even⟩ := JointTest.Witness.good_exists
  have pass : ρ.Passes 0 flat := ⟨flat_short, zero_passes row⟩
  obtain ⟨l, c, ε₁, ε₂, sum, h₁, h₂, h⟩ := near A 0 flat even pass
  let w : Twist R := ⟨R.law.support_nonempty.some, fun _ _ => 0, 0, 0⟩
  have sub := support_subset_of_renyi (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h (fun _ => w) (fun _ _ => none) (by simp)))
  obtain ⟨p, hp⟩ := (l flat).support_nonempty
  obtain ⟨y, y0, hy⟩ : ∃ y, y.1.1 = 0 ∧ y ∈ (c A 0 p w).support := by
    by_contra no
    have e := abs_event_sub_le (D.committed A 0 p w) (c A 0 p w) {y | y.1.1 = 0}
    rw [(PMF.toOuterMeasure_apply_eq_one_iff (D.committed A 0 p w) {y | y.1.1 = 0}).2 (zero A 0 p w),
      show (c A 0 p w).toOuterMeasure {y | y.1.1 = 0} = 0 from not_not.1 (mt event_ne_zero_iff.1 no)] at e
    have := statDist_nonneg (D.listed flat) (l flat)
    norm_num at e
    linarith [h₂ p w]
  have mem := sub (show (p.1, (0, y.2), 0) ∈ _ from (PMF.mem_support_bind_iff ..).2 ⟨p, hp, (PMF.mem_support_bind_iff ..).2 ⟨y, hy,
    (PMF.mem_support_bind_iff ..).2 ⟨0, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).2 (by rw [y0])⟩⟩⟩)
  have hN := reads_nonce row even pass
  have := sphereLaw_prob (n := 257) (by norm_num)
  rw [exactForm ρ row R A 0 flat _ _ even pass, PMF.mem_support_bind_iff] at mem
  obtain ⟨j, -, mem⟩ := mem
  refine mem ((mix_apply _ (reads_direction hN (fun _ => w) (fun _ _ => none) j) _).trans ((lintegral_congr fun u => ?_).trans lintegral_zero))
  have s := shell_lt (j.1 + w.shift) (j.2 + w.shift')
  have : IsProbabilityMeasure (within (Entry.shell ⟨flat, fun t => round (2 ^ 12 * u t), j.1, j.2⟩ w)) := within_prob s
  refine (mix_apply _ (reads_radius hN (fun _ => w) (fun _ _ => none) _ u) _).trans ((lintegral_congr_ae ?_).trans lintegral_zero)
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := chiLaw 257) measurableSet_Ico] with r hr
  refine (PMF.apply_eq_zero_iff ..).2 fun m => ?_
  obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  have r0 : round (2 ^ 10 * r) = 0 := congrArg (·.2.1.1) e
  have := (round_eq_zero_iff.1 r0).2
  linarith [(Radius.ends_mem s.le).1.trans hr.1]

end Glaze.Game.Witness
