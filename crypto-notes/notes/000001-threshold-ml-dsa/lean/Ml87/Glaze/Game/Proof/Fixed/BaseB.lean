import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows for ML-DSA-87, part 2 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underB :
    Under ((11024995136, 19), 147393213572) ∧
    Under ((4244796816, 228), 108996586327) ∧
    Under ((6484041888, 204), 36085783608) ∧
    Under ((13224996672, 13), 335404098981) ∧
    Under ((5993032032, 156), 43174535473) ∧
    Under ((11024998720, 5), 183589402388) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
