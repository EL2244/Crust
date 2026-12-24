import Pingo.Scores.Proof.Fixed.SharpDefs

/-! # The bound at the variances of the rows, part 4 of 4 -/
namespace Pingo.Scores.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underD :
    Under (1889285714, 201548516026) ∧
    Under (52987951, 164995149416) ∧
    Under (812132352, 230685004559) ∧
    Under (22234799, 240921406602) ∧
    Under (1650892857, 93645628036) ∧
    Under (65130808, 271976180656) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem under_1889285714 : Under (1889285714, 201548516026) := underD.1
theorem under_52987951 : Under (52987951, 164995149416) := underD.2.1
theorem under_812132352 : Under (812132352, 230685004559) := underD.2.2.1
theorem under_22234799 : Under (22234799, 240921406602) := underD.2.2.2.1
theorem under_1650892857 : Under (1650892857, 93645628036) := underD.2.2.2.2.1
theorem under_65130808 : Under (65130808, 271976180656) := underD.2.2.2.2.2

end Pingo.Scores.Fixed
