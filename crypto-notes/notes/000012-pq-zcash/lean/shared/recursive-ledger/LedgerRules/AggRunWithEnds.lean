import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.EndedSlotLaws
/-! Kernel run: agg, tower view, standard dials, hQuad in the order with ends. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runE : lose (fastN .stdFour (hQuad .stdFour false false 13 8 16384).ended true) parts = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
