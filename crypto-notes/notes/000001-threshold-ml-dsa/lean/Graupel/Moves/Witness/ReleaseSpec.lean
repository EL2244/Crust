import Graupel.Moves.Witness.Spec
/-! # Graupel under adaptive corruption across resharing: the counts at the last message and at a release, after moves

After a row of moves with falls, honest members of the last committee sign up to their last messages. The claim tests the
rule at a release under the opening key in both directions, and it shows that the last messages of all signers excuse a
message. Counts in Spec shows a win at the last message if none is sent. The claim asks for an evaluator that passes every
block, and whose builds all form the ciphertext (x, 0) for the value and (y, 0) for the bit, with the same products.
MetRelease in Witness/Release/Spec meets both of its cases, outside the premises on the evaluator. No signer falls, so no
fall comes inside a signing run. No claim fills the record in the clear or the record of answered attempts. -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After.Control (passes)
open Graupel.Control (stopped Constant)
open Graupel.Reshare.Control (carried)
open Graupel.Tamper.Release (Opens)

/-- A coordinator runs signers of the last committee that never fall to their last messages, with the report v'. Then the
forger with unbounded time signs, and its shy form gives up if no attempt had a good challenge. At the last message the shy
forger never wins. If v' is the value that x holds and y holds a bit that accepts, the record is filled: the shy forger never
wins at a release either, and the other one wins less often than the keys pass. Otherwise the forger wins at a release
whenever the keys pass, and less often at the last message. -/
def Releases : Prop := Toured fun E L _ F S C c d l => Misses F d → (∀ table streams, E.passes (E.eval table streams)) →
  ∀ (t : Task) I msg, L.t (stop l) ≤ #t.signers → (∀ i ∈ t.signers, i.val < L.n (stop l) ∧ (stop l, i) ∉ fallen C l) →
  I.Nonempty → (∀ a ∈ I, t.Has a) → ∀ x y, Constant E x y → ∀ v' : Fin P4,
  let A (shy : Prop) := around F S C c d fun z => do
    let _ ← toured F d l z
    let p ← lifted F (carried F (stop l) (stopped F.base _ _ (fun _ => v') z.1.pk t I msg t.signers))
    let f ← forger F z msg
    pure (if shy ∧ ∀ a, p a = none then (f.1, Reuse.void) else f)
  forge F S .answered (A True) = 0 ∧ (0 < passes S c d → forge F S .answered (A False) < passes S c d) ∧
  if Graupel.Release.nearest P4 (coefficients x 0) = v' ∧ Graupel.Release.nearest P (coefficients y 0) = 0 then
    forgeBy F S Opens (A True) = 0 ∧ (0 < passes S c d → forgeBy F S Opens (A False) < passes S c d)
  else forgeBy F S Opens (A False) = passes S c d
end Graupel.Reshare.Moves.Control
