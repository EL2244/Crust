import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.QuadHistorySlot
/-! Kernel run: agg, tower view, standard dials, hQuad: 15 leaves pass every clause. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runT : keep (fastN .stdFour (hQuad .stdFour false false 13 8 16384) true) 14 = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
