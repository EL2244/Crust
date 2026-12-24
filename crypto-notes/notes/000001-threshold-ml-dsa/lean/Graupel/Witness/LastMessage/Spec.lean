import Graupel.Witness.RunSpec
/-! # Graupel: controls for the count at the last message

The statements show that the later moment asks more than the first, that its rule decides in both directions, and that
it reads neither the reported value nor the verdict. The control on the rule asks for an evaluator that passes every
block, and it does not ask the premise Correct. No claim here shows that an evaluator meets both, or that an attempt of
the run below has a good challenge. The claims on the rate of signing treat both points. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A signing run whose last round goes to the parties of l alone. The coordinator reports the image under lie of each
true value. The result holds the challenge of each attempt that has a good one. -/
def stopped (lie : Fin P4 → Fin P4) (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) (l : Finset Party) :
    Player F T N (ByAttempt Pick) := do
  let run {β : Type} (p : Code E β) := asks F T N (p.via (primitives F fun _ => 0))
  let ((rid, x), r) ← requested F T N pk t I msg t.signers.toList
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  let c ← run (each 56 fun a => if a ∈ I then
    openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => pickChallenge pk.A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)
    else pure none)
  let r ← round F T N 1 (.inr (.openers o)) t.signers.toList
  let sum (a : Attempt) : ValueShare := ∑ j, (sharesIn (r j) a).getD 0
  let v' (a : Attempt) := (c a).map fun _ => lie (Fin.ofNat P4 (((sum a).val + 2 ^ 7) / 2 ^ 8))
  (fun _ => c) <$> round F T N 1 (.inr (.values v')) l.toList
/-- Each forgery at the first moment is one at the later moment. -/
def Later : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N .opened C A ≤ forge F T N .answered C A
/-- The forger's signature counts if one signer was not sent the last round. If all were, it counts only when no attempt
had a good challenge. Both hold whatever values the coordinator reports, so a false value makes the message count as
signed. -/
def CountsLate : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  (∀ j ∈ t.signers, forge F T N .answered C (fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg (t.signers.erase j); breaker F T N y.1.pk msg) = 1) ∧
  (model F T N).adv (.random Oracle.dist) C (fun r g => (· ∧ ∃ a, (r.1 a).isSome) <$> goal F T N .answered r.2 g)
    (fun y => do let c ← stopped F T N lie y.1.pk t I msg t.signers; (c, ·) <$> breaker F T N y.1.pk msg) = 0
end Graupel.Control
