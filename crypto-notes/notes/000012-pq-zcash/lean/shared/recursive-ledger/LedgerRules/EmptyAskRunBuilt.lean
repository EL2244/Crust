import LedgerRules.StreamingNodeLoss
import LedgerRules.BuiltSlotDesign
/-! Kernel run: agg, the node with the empty ask, standard dials, the built slot. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runNB : @loseN ⟨true⟩ .stdFour ((hQuads .stdFour false 13 8 16384).ended) = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
