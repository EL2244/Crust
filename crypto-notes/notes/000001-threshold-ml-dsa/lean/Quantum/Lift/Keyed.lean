import Quantum.Lift.Witness.Prf
/-! # A keyed function in place of private random oracles: the theorems -/
namespace Quantum.Lift

theorem keyed : Keyed := Lifting.Prf.keyed_holds
theorem beside : Beside := Lifting.Prf.beside_holds
theorem blocks : Blocks := Lifting.Prf.blocks
theorem close : Close := Lifting.Prf.close
theorem fromPrf : FromPrf := Lifting.Prf.fromPrf
theorem inSingles : InSingles := Lifting.Prf.inSingles
theorem tied : Tied := fun _ _ _ _ _ _ _ _ _ => Lifting.Prf.tie
theorem prfWitnesses : PrfWitness.Met ∧ PrfWitness.Passed ∧ PrfWitness.Needed ∧ PrfWitness.TableFree ∧ PrfWitness.NotExact := PrfWitness.all
end Quantum.Lift
