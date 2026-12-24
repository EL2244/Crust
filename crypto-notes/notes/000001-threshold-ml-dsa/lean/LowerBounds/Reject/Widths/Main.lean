import LowerBounds.Reject.Widths.Proof.Box
/-! # Boxes: equal widths are best, the theorems -/
namespace LowerBounds.Reject.Widths

/-- For key parts of one size, replacing every inner half-width by the geometric mean of all of them does not lower
the real factor, whatever the bound. -/
theorem equalWidthsBest : EqualWidthsBest := equalWidthsBest_holds

/-- The integer factor of one coefficient at a common shift is at most the real factor at the verifier's bound
widened by T. -/
theorem boxBelowReal : BoxBelowReal := boxBelowReal_holds

/-- With key parts of one size η and any half-widths above 49 η, an exactly key-free test whose passes verify passes at most
as often as equal real widths at the geometric mean allow at the bound 524,091 + T. -/
theorem boxEqualWidths : BoxEqualWidths := boxEqualWidths_holds

/-- The same with an error ε under free inputs, for p (1 - 2 ε T (1 + 1/π)), at the shift that key parts of mass π
reach. -/
theorem boxErrorEqualWidths : BoxErrorEqualWidths := boxErrorEqualWidths_holds

end LowerBounds.Reject.Widths
