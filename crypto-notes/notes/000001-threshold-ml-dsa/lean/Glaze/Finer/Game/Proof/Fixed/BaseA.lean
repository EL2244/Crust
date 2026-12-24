import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows with cells of 11 bits, part 1 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underA :
    Under ((17556245392, 18), 234735865927) ∧
    Under ((6610544352, 216), 42030021737) ∧
    Under ((16899996672, 13), 267258377626) ∧
    Under ((6409282032, 156), 60702275786) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
