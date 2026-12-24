import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows for ML-DSA-87, part 1 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underA :
    Under ((14399995648, 17), 188235955395) ∧
    Under ((5926041888, 204), 46418627308) ∧
    Under ((12656246672, 13), 238117257931) ∧
    Under ((5201032032, 156), 127781175413) ∧
    Under ((11556243600, 25), 49246772262) ∧
    Under ((4502061600, 300), 97551073435) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
