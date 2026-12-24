import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.QuadHistorySlot
/-! Kernel run: agg, tower view, standard dials, hQuad. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runQuad : lose (fastN .stdFour (hQuad .stdFour false false 13 8 16384) true) parts = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
