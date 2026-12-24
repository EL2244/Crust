import LedgerRules.StreamingNodeLoss
/-! Kernel run: agg, the node with the empty ask, standard dials. -/
namespace LedgerRules.ChainCircuits.Fast
set_option maxRecDepth 100000
theorem runN1true : @loseN ⟨true⟩ .stdFour (hGap .stdFour false 16400) = true := by decide +kernel
end LedgerRules.ChainCircuits.Fast
