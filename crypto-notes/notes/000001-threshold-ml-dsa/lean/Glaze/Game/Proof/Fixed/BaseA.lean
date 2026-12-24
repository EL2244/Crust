import Glaze.Game.Proof.Fixed.BaseDefs

/-! # The bound at the variances of the rows, part 1 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underA :
    Under ((13224998720, 5), 98990974052) ∧
    Under ((4585845360, 60), 90391767381) ∧
    Under ((13806248464, 6), 142352064182) ∧
    Under ((4764864432, 72), 242103682689) ∧
    Under ((14399998208, 7), 289619398837) ∧
    Under ((4949883504, 84), 99394416817) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
