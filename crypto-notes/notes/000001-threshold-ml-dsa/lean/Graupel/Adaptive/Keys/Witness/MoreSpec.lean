import Graupel.Adaptive.Keys.Witness.Spec
/-! # Graupel under adaptive corruption, after influenced keys: the size of the bounds, and the counts after a change

The first claim shows that the bounds have content for the thief of Spec. No such claim stands beside the control Whole. The
other two run honest signers after corruptions, a fixed choice and a fixed change, which may add any vectors to the shares.
They test the rule at the opening and the rule at a release under the opening key in both directions, and they show that
the last message excuses a message. Both ask for an evaluator that passes every block. Releases also asks for the same
fixed ciphertexts and the same products in all builds, and MetRelease in Witness/Release/Spec meets both of its cases,
outside the premises on the evaluator. The halves c1 of these ciphertexts are 0, so the added vectors do not move their
phases. All signers in these runs are honest, so no run reads a picked key in a pad or a gate value. No claim fills the
record inside the premises or in the clear, or has a corruption after the change in such a run. -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker requested stopped Honestly Constant)
open Graupel.Tamper.Release (Opens)

/-- For the thief all advantages in the limits of the claims are 0, for both sources and all counts. So each limit is the size
in Adaptive.Whole.Witness.BoundSpec, at 2 ε for the count in the clear. It lies far below the chance with T corruptions if the
choice and the change pass often. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) d msg rel ε qH M, Disjoint C C' → 1 ≤ T → #C + #C' = T →
  limit F T N (thief dealer F T N C C' () d msg) dealt Dealt.table rel ε qH M = Sizes.size qH M ε 0 ∧
  ∀ c, limit F T N (thief ideal F T N C C' c d msg) drawn Ideal.table rel ε qH M = Sizes.size qH M ε 0
/-- The parties of C are corrupted, the choice and the change are made, and a request goes to the honest signers of l. The
forger's signature does not count at the opening once all signers have opened. If one signer has not, it counts whenever the
keys pass. -/
def Counts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ S c d,
  let A (l : Finset Party) : Adversary S F T N := around S F T N C c d fun table _ => lifted F T N do
    let _ ← requested F T N table.pk t I msg l.toList; breaker F T N table.pk msg
  forge S F T N .opened (A t.signers) = 0 ∧ ∀ j ∈ t.signers, forge S F T N .opened (A (t.signers.erase j)) = passes S c d
/-- The parties of C are corrupted, the choice and the change are made, and a coordinator runs the honest signers to their last
messages with the report v'. Then the forger with unbounded time signs, and its shy form gives up if no attempt had a good
challenge. At the last message the shy forger never wins. If v' is the value that x holds and y holds a bit that accepts,
the record is filled: the shy forger never wins at a release either, and the other one wins less often than the keys pass.
Otherwise the forger wins at a release whenever the keys pass, and less often at the last message. -/
def Releases : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ (v' : Fin P4) S c d,
  let A (shy : Prop) : Adversary S F T N := around S F T N C c d fun table _ => lifted F T N do
    let p ← stopped F T N (fun _ => v') table.pk t I msg t.signers; let f ← breaker F T N table.pk msg
    pure (if shy ∧ ∀ a, p a = none then { f with sig := Reuse.void } else f)
  forge S F T N .answered (A True) = 0 ∧ (0 < passes S c d → forge S F T N .answered (A False) < passes S c d) ∧
  if Release.nearest P4 (coefficients x 0) = v' ∧ Release.nearest P (coefficients y 0) = 0 then
    forgeBy S F T N Opens (A True) = 0 ∧ (0 < passes S c d → forgeBy S F T N Opens (A False) < passes S c d)
  else forgeBy S F T N Opens (A False) = passes S c d
end Graupel.Adaptive.After.Control
