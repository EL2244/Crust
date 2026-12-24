import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.QuadHistorySlot
/-! Kernel run: the recursive view passes every clause of agg on the run that the tower view loses (standard dials, hQuad). -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runC : keep (coreF symOps .stdFour true (hQuad .stdFour false false 13 8 16384) (srt symOps) (Rf symOps .stdFour (hQuad .stdFour false false 13 8 16384))) 15 = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
