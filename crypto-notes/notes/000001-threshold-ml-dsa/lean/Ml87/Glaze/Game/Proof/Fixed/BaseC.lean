import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows for ML-DSA-87, part 3 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underC :
    Under ((4363012320, 60), 125309727592) ∧
    Under ((11024998464, 6), 227194934404) ∧
    Under ((4006514784, 72), 130270947197) ∧
    Under ((11024998208, 7), 125496561095) ∧
    Under ((3879517248, 84), 24463384413) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
