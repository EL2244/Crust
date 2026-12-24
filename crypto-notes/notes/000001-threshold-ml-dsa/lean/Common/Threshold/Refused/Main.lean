import Common.Threshold.Refused.Proof.Swap
/-! # The top theorems on refused commands to reshare -/
namespace Common.Threshold.Refused
theorem exact : Exact := Proof.exact
theorem one_move : OneMove := Proof.oneMove
theorem counts : Counts := Proof.counts
theorem stricter : Stricter := Proof.stricter
theorem plain : Plain := Proof.plain
theorem swap_exact : SwapExact := Proof.swapExact
theorem swap_one_move : SwapOneMove := Proof.swapOneMove
theorem swap_counts : SwapCounts := Proof.swapCounts
theorem routines : Routines := Proof.routines
theorem swap_plain : SwapPlain := Proof.swapPlain
end Common.Threshold.Refused
