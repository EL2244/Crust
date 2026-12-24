import Pingo.Sizes.Proof.Rows

/-! # Pingo with helpers, the hidden sum: the theorems -/
namespace Pingo.Sizes

theorem hiddenSum : HiddenSum := Proof.hiddenSum
theorem draws : Draws := Proof.draws
theorem rowsHold : Rows := Proof.rowsClaim

end Pingo.Sizes
