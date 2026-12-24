import Pingo.Scores.Proof.Fixed.SharpDefs

/-! # The bound at the variances of the rows, part 2 of 4 -/
namespace Pingo.Scores.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underB :
    Under (2645000000, 98990909501) ∧
    Under (76420094, 90472423984) ∧
    Under (1534027777, 148443517482) ∧
    Under (41102038, 60483579209) ∧
    Under (3333333333, 200802542469) ∧
    Under (144928427, 70939290515) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem under_2645000000 : Under (2645000000, 98990909501) := underB.1
theorem under_76420094 : Under (76420094, 90472423984) := underB.2.1
theorem under_1534027777 : Under (1534027777, 148443517482) := underB.2.2.1
theorem under_41102038 : Under (41102038, 60483579209) := underB.2.2.2.1
theorem under_3333333333 : Under (3333333333, 200802542469) := underB.2.2.2.2.1
theorem under_144928427 : Under (144928427, 70939290515) := underB.2.2.2.2.2

end Pingo.Scores.Fixed
