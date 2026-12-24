import Glaze.Game.Proof.Fixed.BaseDefs

/-! # The bound at the variances of the rows, part 2 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underB :
    Under ((15006247952, 8), 207847813923) ∧
    Under ((5272152576, 96), 138757228255) ∧
    Under ((15624997696, 9), 291492224034) ∧
    Under ((5472171648, 108), 205588948764) ∧
    Under ((16256247184, 11), 189085833130) ∧
    Under ((5890209792, 132), 31076567702) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
