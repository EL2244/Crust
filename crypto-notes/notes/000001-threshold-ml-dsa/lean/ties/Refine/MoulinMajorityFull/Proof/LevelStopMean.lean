import Refine.MoulinMajorityFull.Proof.LevelStopEnd
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MeasureTheory
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} (k : Kit G) (level : ℕ)

theorem upperE_le {f g : Drawn → ℝ≥0∞} (hm : Measurable g) (h : f ≤ g) : upperE f ≤ ∫⁻ d, g d ∂Drawn.dist :=
  iInf_le_of_le g (iInf_le_of_le hm (iInf_le_of_le h le_rfl))

theorem stopOn_le_chance (K n : ℕ) (hK : Law.Calls coordinatorAsks (modelCoordinator k n) K) (A : OnBytes.CombinedAdversary G) (r : Rest) :
    stopOn k level n A r (fun g log => ∃ z ∈ log, Bad g z) ≤
      (endGame k K).chance fun pk => meetFin k (A pk) (modelCoordinatorV k n) {} := by
  set P := fun pk => meetFin k (A pk) (modelCoordinatorV k n) {}
  have hc : (endGame k K).chance P =
      (∫⁻ d, fixed (tabG k lastE (Tables.of k r d)) (Game.play (endGame k K) P) true ∂Drawn.dist).toReal := by
    rw [Hop.tools.plays.2]
    congr 1
    exact lazy_gate k lastE r _
  rw [hc]
  have hle : upperE (fun d => haltsOn k level n A (Tables.of k r d) fun log => ∃ z ∈ log, Bad (Tables.of k r d) z) ≤
      ∫⁻ d, fixed (tabG k lastE (Tables.of k r d)) (Game.play (endGame k K) P) true ∂Drawn.dist :=
    upperE_le (measurable_gate k lastE r _) fun d => halts_le_end k level (Tables.of k r d) K n hK A
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  have hne : ∫⁻ d, fixed (tabG k lastE (Tables.of k r d)) (Game.play (endGame k K) P) true ∂Drawn.dist ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂Drawn.dist) ?_ (lintegral_mono fun d => PMF.coe_le_one _ _)
    rw [lintegral_const, one_mul]; exact measure_ne_top _ _
  exact ENNReal.toReal_mono hne hle
end Refine.MoulinMajorityFull.Level
