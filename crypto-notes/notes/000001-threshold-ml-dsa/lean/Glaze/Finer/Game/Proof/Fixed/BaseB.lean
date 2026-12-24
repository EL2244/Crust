import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows with cells of 11 bits, part 2 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underB :
    Under ((15006243600, 25), 122453698890) ∧
    Under ((5389311600, 300), 138194452536) ∧
    Under ((14399995136, 19), 48935224033) ∧
    Under ((5100546816, 228), 231311527412) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
