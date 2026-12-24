import LowerBounds.Reject.Counts.Proof.Claims
/-! # Boxes of any widths, the counts at ML-DSA-65: the theorems -/
namespace LowerBounds.Reject.Counts

/-- With exact key-free simulation, independent key parts of size 4 and boxes of any widths, a pass that meets the
verifier's bound on z takes at least 6.7, 67, 26,500, 4.7e10 and 1e26 attempts at 2, 3, 5, 9 and 17 parties. -/
theorem sizeFour : SizeFour := sizeFour_holds

/-- With exact key-free simulation, independent key parts of size 1, where every ternary vector is possible, and boxes of any widths, a pass that meets the
verifier's bound on z takes at least 1.6, 2.9, 14.5, 820 and 2e7 attempts at 2, 3, 5, 9 and 17 parties. -/
theorem sizeOne : SizeOne := sizeOne_holds

/-- The shift of a stock key reaches 141 on each coefficient with chance at least `2.07 · 10^-17`. -/
theorem stockReaches : StockReaches := stockReaches_holds

/-- With independent stock key parts, boxes of any widths and a key-free proof under free inputs with an L1 error of
2^-63 for each verified pass, a pass that meets the verifier's bound on z takes at least 3.8, 20, 1,600, 6.5e7 and
1.6e19 attempts at 2, 3, 5, 9 and 17 parties. -/
theorem withError : WithError := withError_holds

end LowerBounds.Reject.Counts
