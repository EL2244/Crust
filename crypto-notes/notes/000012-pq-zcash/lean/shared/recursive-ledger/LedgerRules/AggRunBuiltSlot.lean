import LedgerRules.AggTraces
import LedgerRules.DesignLaws
import LedgerRules.BuiltSlotDesign
/-! Kernel run: agg, tower view, standard dials, the built slot. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runB : lose (fastN .stdFour (hQuads .stdFour false 13 8 16384).ended true) parts = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
