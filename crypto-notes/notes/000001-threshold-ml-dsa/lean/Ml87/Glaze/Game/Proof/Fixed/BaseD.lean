import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows for ML-DSA-87, part 4 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underD :
    Under ((4023262320, 60), 220198808158) ∧
    Under ((11024997952, 8), 300937819019) ∧
    Under ((4198019712, 96), 36195554686) ∧
    Under ((12099995648, 17), 67866368398) ∧
    Under ((4882041888, 204), 148597945955) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
