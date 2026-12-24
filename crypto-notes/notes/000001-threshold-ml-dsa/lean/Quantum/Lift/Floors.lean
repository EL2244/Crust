import Quantum.Lift.Proof.Floors
import Quantum.Lift.Proof.OneOracleTie
/-! # Controls on the counts of quantum adversaries and of lifts -/
namespace Quantum.Lift
theorem exactCounts : Floors.Exact := Floors.exact
theorem liftFloors : Floors.Kept ∧ Floors.Own := ⟨Floors.kept, Floors.own⟩
theorem gainSizes : Floors.Sizes ∧ Floors.ClassicalSizes := ⟨Floors.sizes, Floors.classicalSizes⟩
theorem twoStepsMet : Floors.StepsMet := fun rank h => ⟨Lifting.fips_apart rank, Lifting.fips_near rank h⟩
end Quantum.Lift
