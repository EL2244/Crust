import Ogive.Proof.Circuit.Needs
import Ogive.Proof.Circuit.Moves
/-! # The claims on the circuit of a kit -/
namespace Ogive.Wires
theorem claims : Shapes ∧ Counts ∧ Computes ∧ Sums ∧ Runs ∧ Spreads ∧ Needs ∧ Hides ∧ Models ∧ Solvable ∧ Plays ∧ Moves :=
  ⟨shapes, counts, computes, sums, runs, spreads, needs, hides, models, solvable, plays, moves⟩
end Ogive.Wires
