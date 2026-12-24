import Glaze.Game.Proof.Fixed.BaseDefs

/-! # The bound at the variances of the rows, part 3 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underC :
    Under ((17556246672, 13), 212421293435) ∧
    Under ((6185997936, 156), 83553843968) ∧
    Under ((17556246416, 14), 332936972090) ∧
    Under ((6413017008, 168), 45144285043) ∧
    Under ((13224997952, 8), 92875446987) ∧
    Under ((4507152576, 96), 22033376198) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
