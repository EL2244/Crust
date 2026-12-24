import Quantum.Lift.Proof.Recipe
import Quantum.Lift.Witness.Lattices
import Quantum.Lift.Proof.Planting
import Quantum.Lift.Witness.Further
import Quantum.Lift.Proof.Bare
import Quantum.Lift.Witness.Lift
import Quantum.Lift.Witness.Degree
import Quantum.Lift.Witness.Ladder
/-! # From classical proofs to quantum adversaries: the theorems -/
namespace Quantum.Lift
open Lifting

theorem lift : Quantum.Claim := ⟨mixtures, Lifting.born, replace, around, serve, Lifting.lift, trims, unrolls, pads, unaided⟩
theorem bothWays : BothWays := Lifting.bothWays
theorem degree : Tilted ∧ Mixed ∧ Permuted := ⟨Weights.tilted, Weights.mixed, Weights.permuted⟩
theorem twoSteps : TwoSteps := TwoStep.twoSteps
theorem advantages : Advantages := Lifting.advantages
theorem keyOnly : KeyOnlyQuantum := keyOnlyQuantum
theorem reductions : PassingQuantum ∧ PlantingQuantum := ⟨passingQuantum, plantingQuantum⟩
theorem further : FurtherQuantum ∧ EmbedQuantum ∧ HintQuantum ∧ Composes := ⟨furtherQuantum, embedQuantum, hintQuantum, composes⟩
theorem manyKeys : ManyQuantum ∧ ManyStockQuantum := ⟨manyQuantum, manyStockQuantum⟩
theorem manyKeysMet : FurtherWitness.Met := FurtherWitness.met
theorem stock : StockQuantum := stockQuantum
theorem oneOracle : OneOracleQuantum ∧ OneOracleSizes := ⟨oneOracleQuantum, oneOracleSizes⟩
theorem recipe : RecipeQuantum ∧ ReleasedQuantum ∧ RecipeSizes := ⟨recipeQuantum, releasedQuantum, recipeSizes⟩
theorem lattices : LatticesQuantum ∧ ReleasedLatticesQuantum ∧ GaussianSizes := ⟨latticesQuantum, releasedLatticesQuantum, gaussianSizes⟩
theorem hiddenLowPart : StockHiddenQuantum := stockHiddenQuantum
theorem manyKeysSize : ManySize := manySize
theorem latticesMet : LatticesWitness.Met ∧ LatticesWitness.Leaks ∧ LatticesWitness.SideDecides ∧ LatticesWitness.NeedsFour :=
  ⟨LatticesWitness.met, LatticesWitness.leaks, LatticesWitness.sideDecides, LatticesWitness.needsFour⟩
theorem bareMu : BareQuantum ∧ BareSizes := ⟨bareQuantum, bareSizes⟩
theorem witnesses : (LiftWitness.LogsFail ∧ LiftWitness.OneQuery ∧ LiftWitness.NeedsRun ∧ LiftWitness.CountsVoid ∧
    LiftWitness.Programmed) ∧ DegreeWitness.Sees ∧
    DegreeWitness.Collides ∧ LadderWitness.Met :=
  ⟨LiftWitness.witnesses, DegreeWitness.sees, DegreeWitness.collides, LadderWitness.met⟩
end Quantum.Lift
