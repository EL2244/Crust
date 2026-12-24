import Graupel.Trace.Statement.Block
import Graupel.Witness.CorrectSpec
/-! # From the list of calls to the premise on the evaluator

The claim restates the premise `Evaluator.RunsCircuit` with the list in the place of the program. It speaks of all tables
and all blocks. A test meets one table and one block, and no claim leads from there to all. -/
namespace Graupel.Trace
open Graupel.Proof.Noise (Follows)
open Graupel (Evaluator GoodChallenge)

/-- An evaluator runs the circuit just if it follows the list, with tested elements for the constants of all blocks. As
in `RunsCircuit`, value gives the ciphertext of v at all integer vectors, and it is ctValue at good challenges. -/
def Lifted : Prop := ∀ E : Evaluator, E.RunsCircuit ↔ ∃ value bounds pick,
  (∀ T b k c, GoodChallenge c → value T b k c = E.ctValue T b k c) ∧ Tested (usedIn .univ) pick ∧
    Follows ({ E with ctValue := value } : Evaluator).host bounds (fun α => unfolded lines (pick α)) results
end Graupel.Trace
