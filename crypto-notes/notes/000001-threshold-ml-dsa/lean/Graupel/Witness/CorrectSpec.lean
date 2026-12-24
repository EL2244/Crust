import Graupel.Statement.Circuit.Program
import Graupel.Statement.Reductions.Thin
/-! # Graupel: the hypothesis on the evaluator can be met, and it can fail

The hypothesis Evaluator.Correct follows from a hypothesis on code alone: the evaluator's outputs come from a run of the
circuit on the table's rows, its noise bounds lie above the exact ones, and all builds send these ciphertexts,
with the specification's products (Witness/Builds/RoundingSpec covers other builds). Some evaluator of this kind passes a block on
every table. In the proof that block has all streams 0, and its run and the public constants are chosen for it. No
evaluator is written out as a program, and no claim says how often the blocks of an implementation pass. Some
evaluator that passes one block for each table meets the hypothesis (Witness.Rare), and so does each one that passes
none, so no witness here is a scheme that signs at a known rate. `Graupel/Witness/Delivery` has an evaluator, which is no
program, that passes every block and meets the hypothesis. An evaluator that passes a block on each table and
drops the rejection step misses the hypothesis. -/
noncomputable section
namespace Graupel.Evaluator
open Graupel.Proof.Noise (Follows)
open Graupel.Proof.Noise.Slots (Short program outputs)

/-- E passes a block if and only if the block's noise bounds pass the test. On such a block the ciphertexts are those of a
run of the circuit, with public constants that hold the right values, and the bounds lie above the exact ones. The
ciphertext of v is read at good challenges alone: value is the circuit's formula at all integer vectors. The predicate
reads ctValue and ctReject, which are the parties' ciphertexts under Alike alone. -/
def RunsCircuit (E : Evaluator) : Prop :=
  ∃ value, (∀ T b k c, GoodChallenge c → value T b k c = E.ctValue T b k c) ∧ ∃ (C : Short) (bounds : E.Block → _),
    C.Fits ∧ Follows ({ E with ctValue := value } : Evaluator).host bounds (program C) outputs
/-- E passes some block on each table. -/
def Passes (E : Evaluator) : Prop := ∀ T, ∃ α, E.passes (E.eval T α)
/-- E with an encryption of 0 in place of 1 - b, so that no attempt is rejected. -/
def neverRejects (E : Evaluator) : Evaluator := { E with rejectAt := fun _ _ _ _ _ => 0 }

/-- An evaluator that runs the circuit, with builds that are alike, is right for all keys but a set of chance
2 ^ (-130.91). -/
def Circuit : Prop := ∀ E : Evaluator, E.RunsCircuit → E.Alike → E.Correct (2 ^ (-130.91 : ℝ))
/-- Some evaluator runs the circuit, passes one block or more on each table, and meets the hypothesis. -/
def Met : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ E.Passes ∧ E.Correct (2 ^ (-130.91 : ℝ))
/-- An evaluator that passes no block meets the hypothesis with no error. -/
def Idle : Prop := (∃ E : Evaluator, ∀ b, ¬ E.passes b) ∧ ∀ E : Evaluator, (∀ b, ¬ E.passes b) → E.Correct 0
/-- Control: without the rejection step, an evaluator that passes a block on each table is wrong on every key. -/
def Missed : Prop := ∀ E : Evaluator, E.Passes → (∀ κ, ¬ E.neverRejects.Right κ) ∧ ∀ ε < 1, ¬ E.neverRejects.Correct ε
def Witnesses : Prop := Circuit ∧ Met ∧ Idle ∧ Missed
end Graupel.Evaluator
