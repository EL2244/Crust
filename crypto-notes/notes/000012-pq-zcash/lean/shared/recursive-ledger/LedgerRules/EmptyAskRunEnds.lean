import LedgerRules.StreamingNodeLoss
/-! Kernel run: agg, the node with the empty ask, standard dials. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runNEtrue : @loseN ⟨true⟩ .stdFour ((hQuad .stdFour false false 13 8 16384).ended) = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
