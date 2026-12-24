import LedgerRules.AggRunGapSlot
import LedgerRules.AggRunQuadSlot
import LedgerRules.AggRunWithEnds
import LedgerRules.AggRunRecursive
import LedgerRules.AggRunUnderCap
import LedgerRules.TowerAggSize
import LedgerRules.ViewAllGames
import LedgerRules.SortingFormGames
/-! agg at the standard dials: the tower view LOSES at 16 leaves (met to 15: aggGap); the recursive view passes the same run. -/
namespace LedgerRules.ChainCircuits.Fast
open Safe SortingForm
theorem quadOk : Par.stdFour.QuadOk false false 13 8 16384 := Sw.quadOk ⟨false, false, true, true⟩ _ _
theorem lawQuad : Nonempty (Law symOps .stdFour (hQuad .stdFour false false 13 8 16384)) := have ⟨hl, hm, hw, _⟩ := hQuad_start quadOk.start
  ⟨hQuad_law _ quadOk.ok hl 13 8 16384 (ord_of ord) (numInj_sym _) (split_plain _ _) hm hw⟩
theorem agg_lost : Lost16 .stdFour (hGap .stdFour false 16400) true ∧ Lost16 .stdFour (hQuad .stdFour false false 13 8 16384) true ∧
    Lost16 .stdFour (hQuad .stdFour false false 13 8 16384).ended true :=
  ⟨lost_of (hGap_law _ false stdFour_ok _ (ord_of ord) (numInj_sym _) nofun) runGap, lawQuad.elim (lost_of · runQuad), (Nd.duties_end quadOk ord).elim fun l _ => lost_of l runE⟩
theorem agg_kept : keep (nodeC .stdFour (hQuad .stdFour false false 13 8 16384) true Term symOps) 15 = true ∧
    keep (node .stdFour (hQuad .stdFour false false 13 8 16384) true none Term symOps) 14 = true :=
  lawQuad.elim fun l => ⟨(congrArg (keep · 15) (core_fast symOps .stdFour true _ l)).trans runC, (congrArg (keep · 14) (node_fast symOps .stdFour true _ l)).trans runT⟩
end LedgerRules.ChainCircuits.Fast
#print axioms LedgerRules.ChainCircuits.Fast.agg_lost
#print axioms LedgerRules.ChainCircuits.Fast.agg_kept
