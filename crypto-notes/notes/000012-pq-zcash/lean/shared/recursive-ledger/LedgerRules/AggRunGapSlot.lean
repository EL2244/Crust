import LedgerRules.AggTraces
import LedgerRules.DesignLaws
/-! Kernel run: agg, tower view, standard dials, hGap. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runGap : lose (fastN .stdFour (hGap .stdFour false 16400) true) parts = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
