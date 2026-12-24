import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows with cells of 11 bits, part 4 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underD :
    Under ((4942514784, 72), 186341447040) ∧
    Under ((13224998208, 7), 201548633004) ∧
    Under ((4803517248, 84), 114430004567) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
