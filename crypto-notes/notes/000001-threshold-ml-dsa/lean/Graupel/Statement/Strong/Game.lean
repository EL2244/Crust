import Graupel.Proof.WeightsSpec
import Graupel.Statement.Game
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel: the game for strong unforgeability at the last message

A signature is marked by its commitment hash. The adversary wins with a valid signature whose hash was picked by no
answered attempt on the message, or with two different valid signatures on the message that have one hash. An attempt is
answered once all honest signers of its request have sent their last message for it on the same inputs. Its hash is
excused whether or not the attempt passed the rejection test and the coordinator reported true values. The count is of
attempts and not of requests. One approved request may name 56 attempts, so it excuses up to 56 hashes, about half of
them with no signature released in an honest run. A signature is a decoded triple, and the encoding of FIPS 204 gives
each accepted triple one string (Fips204.Main.canonical). -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (w : Log (scheme F T N))

/-- The request on which party c started the run, with its batch. -/
def requestOf (c : Party) (run : ℕ) : Option (Request types × Digest) := w.events.findSome? fun
  | .step c' run' (.inl (.sign r)) .. => if c' = c ∧ run' = run then r.aux.getRight?.map fun b => (r, b.1) else none
  | _ => none
/-- The bodies that party c accepted for the batch rid. -/
def bodiesOf (c : Party) (rid : Digest) : Option Bodies :=
  (w.events.findSome? fun
    | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
    | _ => none).bind fun run => w.events.findSome? fun
      | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
      | _ => none
/-- Attempt a of the request r is answered on the openers o, on the same pad inputs or not. -/
def AnsweredOn (r : Request types) (o : Attempt → ByParty Opener) (a : Attempt) : Prop := ∃ view v', (v' a).isSome ∧
  (model F T N).Enough w r.share (Finished F T N w (view, o, v') · r) ∧
  ∀ c ∈ r.signers, (model F T N).Honest w r.share c → Finished F T N w (view, o, v') c r
/-- The pick of step W2 for one attempt. -/
def pickOf (A : Mat) (μ : Bytes) (S : Finset Party) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Code E (Option Pick) :=
  openAll S (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
    | none => pure none
    | some streams => pickChallenge A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)
/-- The commitment hashes that answered attempts on the message picked, computed again for each answer of step W2. -/
def marks (h : Threshold.Holding types) (msg : Bytes) : Code E (List Bytes) := do
  let μ ← digest shake w.pub.pk msg
  List.flatten <$> w.events.mapM fun
    | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim (pure []) fun (r, rid) =>
        (bodiesOf F T N w c rid).elim (pure []) fun x => (fun p => (List.finRange 56).filterMap fun a => (p a).map fun y => List.ofFn y.1) <$>
          each 56 fun a => if r.share = h ∧ r.msg = msg ∧ AnsweredOn F T N w r o a then pickOf w.pub.A μ r.signers rid x o a
            else pure none
    | _ => pure []
/-- A valid signature whose commitment hash is not among the marks. -/
def unmarked : Goal (scheme F T N) (Forgery types) := fun f g => do
  let ok ← (model F T N).valid g.log 4 f
  let m ← (marks F T N g.log f.origin f.msg).via (primitives F fun _ => 0)
  pure (ok ∧ f.sig.ct ∉ m)
/-- Two different valid signatures with one commitment hash. -/
def twice : Goal (scheme F T N) (Forgery types × Sig) := fun (f, s) g => do
  let ok ← (model F T N).valid g.log 4 f
  let ok' ← (scheme F T N).verify g.log.pub f.origin.key f.msg s
  pure (ok ∧ ok' ∧ s.ct = f.sig.ct ∧ s ≠ f.sig)
/-- An adversary of the game that outputs a forgery and a second signature. -/
abbrev StrongAdversary := Threshold.Adversary (scheme F T N) (Forgery types × Sig)
/-- The chance that A reaches one of the two goals, with the parties of C corrupt. -/
def forgeStrong (C : Finset Party) (A : StrongAdversary F T N) : ℝ := (model F T N).adv (.random Oracle.dist) C
  (fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))) A
end Graupel
