import Pingo.Scores.Proof.Fixed.SharpDefs

/-! # The bound at the variances of the rows, part 3 of 4 -/
namespace Pingo.Scores.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underC :
    Under (3451562500, 169843924363) ∧
    Under (102048219, 118637763802) ∧
    Under (1062019230, 245682608104) ∧
    Under (29143170, 45611904960) ∧
    Under (4033333333, 180776411997) ∧
    Under (148490927, 59520413901) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem under_3451562500 : Under (3451562500, 169843924363) := underC.1
theorem under_102048219 : Under (102048219, 118637763802) := underC.2.1
theorem under_1062019230 : Under (1062019230, 245682608104) := underC.2.2.1
theorem under_29143170 : Under (29143170, 45611904960) := underC.2.2.2.1
theorem under_4033333333 : Under (4033333333, 180776411997) := underC.2.2.2.2.1
theorem under_148490927 : Under (148490927, 59520413901) := underC.2.2.2.2.2

end Pingo.Scores.Fixed
