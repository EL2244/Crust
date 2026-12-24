import Graupel.Statement.Liveness
import Graupel.Statement.Release.Claim
import Graupel.Witness.LastMessage.Spec
/-! # Graupel: controls for the count at a true release

The statements show that the count at a true release asks more than the count at the last message, and that its rule
reads the reported value, the accept bit and the pad inputs, in both directions. The controls use the forger with
unbounded time after a signing run in which all signers get the last round. They ask for an evaluator that passes every
block, and the first ones do not ask the premise Correct. The evaluators of CountsRelease give fixed ciphertexts, which are wrong
on each key, so they meet Correct at ε ≥ 1 alone. CountsApart asks for builds that differ on all inputs. BitSpec bounds from below how often a run with one attempt is answered, for at
most four signers. The last five claims also run under the premise. Each control here sends one request on one message. TwoSpec
tests that an entry belongs to its request, BitSpec tests the bit alone and the value alone, and UnlockedSpec cuts the lock. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- Each forgery at the last message is one at a true release. -/
def LaterStill : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N .answered C A ≤ Release.forge F T N C A
/-- All builds form the ciphertexts (x, 0) for v and (y, 0) for 1 - b, and they form the same products. -/
def Constant (E : Evaluator) (x y : RQ) : Prop := (∀ i table b k c, E.valueAt i table b k c = (x, 0)) ∧
  (∀ i table b k g, E.rejectAt i table b k g = (y, 0)) ∧ ∀ i j, E.switch i = E.switch j
/-- The coordinator reports v' for each attempt to all signers. If v' is not the value that x holds, or y holds a bit that
rejects, the forger's signature counts. If v' is that value and the bit accepts, it counts only when no attempt had a
good challenge. -/
def CountsRelease : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ v' : Fin P4,
  let opens := Release.nearest P4 (coefficients x 0) = v' ∧ Release.nearest P (coefficients y 0) = 0
  (¬ opens → Release.forge F T N C (fun i => do
    let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) = 1) ∧
  (opens → (Env.random Oracle.dist).Pr (Release.play F T N C (fun i => do
      let c ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; (c, ·) <$> breaker F T N i.1.pk msg) >>= fun r =>
    (· ∧ ∃ a, (r.1.1 a).isSome) <$> Release.goal F T N r.2.2 r.1.2 r.2.1) = 0)
/-- If the builds of two signers never give the same input to the pad of the lock, the forger's signature counts, whatever
values the coordinator reports. -/
def CountsApart : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ j ∈ t.signers, ∀ j' ∈ t.signers, (∀ p p' : Secrets, p.id = j → p'.id = j' → ∀ view a k k' v v',
    (Release.padInputs F p view a k v).1 ≠ (Release.padInputs F p' view a k' v').1) → ∀ lie,
  Release.forge F T N C (fun i => do let _ ← stopped F T N lie i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) = 1
/-- The premises of the two controls can be met, at the value 0 with either bit, and by builds of the parties 0 and 1 that
differ in their products alone. -/
def MetRelease : Prop :=
  (∀ b : Fin 2, ∃ E y, (∀ table streams, E.passes (E.eval table streams)) ∧ Constant E 0 y ∧
    Release.nearest P4 (coefficients 0 0) = 0 ∧ Release.nearest P (coefficients y 0) = b) ∧
  ∃ (E : Evaluator) (F : Primitives E), (∀ table streams, E.passes (E.eval table streams)) ∧
    (∀ i j, E.valueAt i = E.valueAt j ∧ E.rejectAt i = E.rejectAt j) ∧ ∀ p p' : Secrets, p.id = 0 → p'.id = 1 → ∀ view a k k' v v',
      (Release.padInputs F p view a k v).1 ≠ (Release.padInputs F p' view a k' v').1

/-! ## Under the premise -/
/-- The forger with unbounded time, after a run with true reports. -/
def afterTrue (t : Task) (I : Finset Attempt) (msg : Bytes) : Adversary F T N := fun i => do
  let _ ← stopped F T N id i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
/-- Let all blocks pass and the builds be alike. After a lucky run the message counts as signed, so the forger's signature
does not count, unless the evaluator is wrong for the key or the dealer's errors are long. -/
def Excuses : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike → (∀ b, E.passes b) →
  Release.forge F T N C (afterTrue F T N t I msg) ≤ 1 - (Live.luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)))
/-- For some evaluator inside the premise, which is no program, and each hash and honest setting, some PRF gives such a
release with chance 1 / 50,001 or more. The PRF is chosen by averaging and is not secure. -/
def ExcusesOften : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧ ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 →
  (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    ∃ prf, Release.forge (E := E) ⟨hash, prf⟩ T N C (afterTrue _ T N t I msg) ≤ 1 - 1 / 50001
/-- If all blocks pass, there is a value such that the forger's signature nearly always counts after the coordinator reports
it on each attempt. At the last message it does not count once an attempt has a good challenge (CountsLate), and Answered
with BitOften bounds this chance. -/
def FalseValue : Prop := Honestly fun E F T N C t I msg => (∀ b, E.passes b) → ∃ v' : Fin P4, 1 - 56 / P4 ≤
  Release.forge F T N C fun i => do let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
/-- The premise of CountsApart can be met inside the premise Correct, by builds that pass all blocks and differ in their
products alone, under a made-up hash. In the proof each build moves the halves c1 by 0, 1 or -1. -/
def ApartInside : Prop := ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-990 : ℝ)) ∧
  (∀ table streams, E.passes (E.eval table streams)) ∧ (∀ i j, E.valueAt i = E.valueAt j ∧ E.rejectAt i = E.rejectAt j) ∧
  ∀ p p' : Secrets, p.id = 0 → p'.id = 1 → ∀ view a k k' v v',
    (Release.padInputs F p view a k v).1 ≠ (Release.padInputs F p' view a k' v').1
/-- A made-up hash. It gives a parity on a half c1, and the digest of the first half on the inputs of the lock's pad. -/
def madeUp (E : Evaluator) : HashInput E → Digest
  | .half c => if (coefficients c 0).val % 2 = 0 then 0 else 1 | .lock _ l => l 0 | _ => 0
/-- The products decide, under the premise. Two evaluators differ in their products alone, and run with one hash and one PRF.
With alike builds a run of two signers with true reports is released with chance 1 / 50,001 or more, and with the other
products it never is. Under this hash all views collide and the pad inputs read the parity of the first half alone. That the
record reads the other halves and the ciphertext for v rests on Tied in Release.Reading. -/
def Contrast : Prop := ∃ (E : Evaluator) (switch : _), let E' : Evaluator := { E with switch }
  E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ E'.Correct (2 ^ (-990 : ℝ)) ∧ ∀ msg, ∃ prf,
    Release.forge (E := E) ⟨madeUp E, prf⟩ 2 2 ∅ (afterTrue _ 2 2 ⟨{0, 1}, 0⟩ {0} msg) ≤ 1 - 1 / 50001 ∧
    Release.forge (E := E') ⟨madeUp E', prf⟩ 2 2 ∅ (afterTrue _ 2 2 ⟨{0, 1}, 0⟩ {0} msg) = 1
end Graupel.Control
