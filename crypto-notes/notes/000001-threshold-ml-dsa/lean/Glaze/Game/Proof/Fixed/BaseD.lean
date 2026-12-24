import Glaze.Game.Proof.Fixed.BaseDefs

/-! # The bound at the variances of the rows, part 4 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underD :
    Under ((15006246928, 12), 338693330536) ∧
    Under ((5004228864, 144), 91458608852) ∧
    Under ((16256245904, 16), 338552461311) ∧
    Under ((5415055152, 192), 54681636522) ∧
    Under ((16899994880, 20), 190446093822) ∧
    Under ((5863381440, 240), 130175475296) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
