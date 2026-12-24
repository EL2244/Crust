import LowerBounds.Copies.Rings.Proof
/-! # Silence limits packing over rings: the theorems -/
namespace LowerBounds.Copies.Rings

/-- Products of whole values need as many live parties over a ring as squares do over a field. -/
theorem whole : Whole := whole_holds

/-- With lanes, one pair of wires decides. -/
theorem lanes : Lanes := lanes_holds

end LowerBounds.Copies.Rings
