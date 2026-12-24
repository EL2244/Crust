import Pingo.Scores.Proof.Fixed.SharpDefs

/-! # The bound at the variances of the rows, part 1 of 4 -/
namespace Pingo.Scores.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underA :
    Under (4408333333, 188502864511) ∧
    Under (131095094, 154297138478) ∧
    Under (1972321428, 174646805938) ∧
    Under (55916522, 127288667421) ∧
    Under (3852083333, 101673401417) ∧
    Under (152095094, 50351891525) ∧
    Under (1406250000, 262719167779) ∧
    Under (54470094, 144340409723) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem under_4408333333 : Under (4408333333, 188502864511) := underA.1
theorem under_131095094 : Under (131095094, 154297138478) := underA.2.1
theorem under_1972321428 : Under (1972321428, 174646805938) := underA.2.2.1
theorem under_55916522 : Under (55916522, 127288667421) := underA.2.2.2.1
theorem under_3852083333 : Under (3852083333, 101673401417) := underA.2.2.2.2.1
theorem under_152095094 : Under (152095094, 50351891525) := underA.2.2.2.2.2.1
theorem under_1406250000 : Under (1406250000, 262719167779) := underA.2.2.2.2.2.2.1
theorem under_54470094 : Under (54470094, 144340409723) := underA.2.2.2.2.2.2.2

end Pingo.Scores.Fixed
