import RobustTools.Proof.BatchFigures
import RobustTools.Statement.BatchMoreRings
import SeedEngine.MoreRings.Proof
/-! The bound at size with several further rings. -/
namespace RobustTools.Proof
open Finset SeedEngine.MoreRings.Proof

theorem batchesMoreRings_of (h : Batches) : BatchesMoreRings := fun G _ _ _ E ok X M hX robust l s r salt seed k α A N hN cap a b c d =>
  (h G E ok X M hX robust (by rw [k]; norm_num) (fun c => k ▸ least s r c (mem_univ _)) 1 (.inl rfl) α A N hN).trans_lt
    (bound_lt E X (digest s) (perCall_lt X s (mono (subset_univ _) r)).le (perLink_le X s r) salt seed k N 1 le_rfl cap a b c d)

end RobustTools.Proof
