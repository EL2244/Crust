import Refine.OgiveGame.Statement.Keepers
import Ogive.Proof.Shared.Countable
import Common.Threshold.Proof.Average
import Common.Hops.Proof.LawPlay
/-! # The mean over tables -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common MeasureTheory
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Ogive (Ora)
variable {f : Shape} {Y : Setup f}

deriving instance Countable for Ogive.Use
deriving instance Countable for Ogive.Request
deriving instance Countable for Ogive.Point
deriving instance Countable for Ogive.Keyed
instance (z : Ora f Y.Γ) : DiscreteMeasurableSpace z.Ans := ⟨fun _ => trivial⟩
theorem drawn_ae : ∀ᵐ g ∂Threshold.Witness.drawn (Ora.law (f := f) (Γ := Y.Γ)), Drawn (Y := Y) g := by
  refine ae_all_iff.2 fun z => ?_
  have : ∀ᵐ v ∂z.law.toMeasure, v ∈ z.law.support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    exact Set.disjoint_left.2 fun _ a b => b a
  rw [← Measure.infinitePi_map_eval (fun z : Ora f Y.Γ => z.law.toMeasure) z] at this
  exact ae_of_ae_map (measurable_pi_apply z).aemeasurable this
theorem measurable_drawn : MeasurableSet {g : Y.Tables | Drawn g} := by
  rw [show {g : Y.Tables | Drawn g} = ⋂ z, (fun g : Y.Tables => g z) ⁻¹' z.law.support from
    Set.ext fun _ => by simp only [Set.mem_setOf_eq, Drawn, Set.mem_iInter, Set.mem_preimage]]
  exact MeasurableSet.iInter fun z => measurable_pi_apply _ MeasurableSet.of_discrete
/-- A bound on each drawn table holds in the mean. -/
theorem mean_le (w : Y.Tables → ENNReal) (one : ∀ g, w g ≤ 1) (p : Prog (Ora f Y.Γ) Ora.Ans Bool) (h : ∀ g, Drawn g → w g ≤ fixed g p true) :
    mean w ≤ (lazy Ora.law p (fun _ => none) true).toReal := by
  rw [lazy_eq_lintegral]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ?_
  · exact (lintegral_mono fun g => PMF.coe_le_one _ _).trans (by simp)
  let u (g : Y.Tables) : ENNReal := if Drawn g then fixed g p true else 1
  refine (iInf_le _ u).trans ((iInf_le _ (Measurable.ite measurable_drawn (measurable_fixed p true) measurable_const)).trans
    ((iInf_le _ fun g => ?_).trans (lintegral_congr_ae ?_).le))
  · dsimp only [u]
    split
    · exact h g ‹_›
    · exact one g
  · exact drawn_ae.mono fun g hg => if_pos hg
end Refine.Ogive.Play
