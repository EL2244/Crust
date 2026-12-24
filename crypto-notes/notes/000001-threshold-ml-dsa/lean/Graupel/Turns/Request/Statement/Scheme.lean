import Graupel.Turns.Request.Statement.Rule
import Graupel.Statement.OneMore.Game
import Graupel.Statement.Strong.Game
/-! # Graupel with the response on request

In its last round (step W3, which is R3 in specs/graupel.md) a party of Graupel sends two values for each attempt: its
share of the lock and its masked share of z. Here it sends the locks alone and keeps the masked shares of z, apart from
the batch. On a request for a share it sends the share of one attempt and drops it. It drops all kept shares of a batch
when it next opens attempts of that batch (a step W1 that passes its tests), and the shares of one view at an order to
abandon that names this view. The shares outlast the batch. Orders stand for a timer that drops shares and reads no secret,
since the adversary may give them at any time, one for each view. A timer that reads a secret is not covered. All other
steps are those of Graupel.step.

The game, the caps and all goals are Graupel's, read on the new log. There the message with the locks stands for
Graupel's last message. So the moment answered falls when all honest signers have sent their locks, for an attempt that
was accepted or not and on a true value or not. A signer's share of z may leave once its own locks have, so before that
moment, after it, or never. No bound counts at the request for a share. Release counts at a pass: all honest signers
have sent their locks on the true value, for an attempt that the rejection test accepts (specs/graupel.md calls the message
released). It reads the test from ciphertexts, and at one more ε in the clear, at least as late as proofs/graupel.md. The bounds hold whatever a party keeps or drops, so they do not
test these rules. Keeps states the rules on one store, and Filed ties the store to the runs. Converse needs only that a
share can be had at once.

This is Graupel itself on request, one case of the form on request in Rule. The relay also carries Graupel's bounds at a true release to the count at a pass
(AtPass and InClear in Release). No specification defines this scheme, and no code runs it. Form 0 of
Graupel by turns (Graupel/Turns/Crew/Statement/Protocol) has crews, helpers and approvers. With none of these it still differs: its first view hashes the signer
set, and its mask on the openers hashes the batch, the crew, the signer set, μ and
the approval values. Graupel/Turns/Crew/Statement/OnRequest puts the store below on form 0 and states its classical bound.

As in Graupel.step, a party may keep several signing runs on one batch. In specs/graupel.md a batch has one open session at a time, and a new request to sign on
it is out of order while one is open. Here an order drops kept shares alone and ends no open run. So a run that is still open after
a later W1, or after an order for its view, can go on to W3, keep its shares and send them on request, and a batch can
hold shares of several views. An order that names no kept share changes nothing, and each order gets the reply done. The
limits of Graupel's game stand (Graupel/Statement/Game): a dealer, static corruption, the same public code at all honest
parties outside the products with the lock secrets, and no state that is copied, restored or leaked. -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold

/-- What a party keeps beside its state in Graupel. session gives the batch and the view on which a signing run opened its
attempts. It holds public values, it is never erased here, and its first value 0 is never read (see Filed). held gives
the kept share of an attempt of a batch, with that view. -/
structure Store where (session : ℕ → Digest × Digest) (held : Digest → ByAttempt (Digest × ResponseShare))
/-- The new inputs: the request for the share of one attempt of a batch, and the order to abandon. -/
inductive Ask | response (rid : Digest) (a : Attempt) | abandon (view : Digest)
/-- What a party sends: another message or reply of Graupel, the locks, or one masked share of z. -/
inductive Sent | same (y : Output) | locks (x : ByAttempt LockShare) | response (z : ResponseShare)
/-- The last message is cut to its locks. -/
def sent : Output → Sent | .responseShares x => .locks fun a => (x a).map (·.1) | y => .same y
/-- Step W1 notes the batch and the view of the run, and drops the kept shares of the batch. -/
def Store.opened (s : Store) (run : ℕ) (rid view : Digest) : Store :=
  ⟨update s.session run (rid, view), update s.held rid fun _ => none⟩
/-- Step W3 keeps its shares of z under the batch and the view of the run. -/
def Store.filed (s : Store) (run : ℕ) (x : ByAttempt (LockShare × ResponseShare)) : Store := let (rid, view) := s.session run
  { s with held := update s.held rid fun a => ((x a).map fun y => (view, y.2)).or (s.held rid a) }
/-- All other steps leave the store as it is. -/
def keep (run : ℕ) : Command types ⊕ Input → Output → Store → Store
  | .inl (.sign ⟨_, _, _, .inr (rid, _)⟩), .openers view .., s => s.opened run rid view
  | _, .responseShares x, s => s.filed run x
  | _, _, s => s
/-- A request sends the kept share and drops it, or is refused. An order drops the shares of its view. -/
def serve : Ask → Store → Sent × Store
  | .response rid a, s => (s.held rid a).elim (.same .refused, s) fun y =>
      (.response y.2, { s with held := update s.held rid (update (s.held rid) a none) })
  | .abandon view, s => (.same .done, { s with held := fun rid a => (s.held rid a).filter (·.1 ≠ view) })
/-- The locks stand for Graupel's last message, with 0 in place of each share of z. No rule or goal reads that place. The
log leaves out answers to requests, so the last case is never read. -/
def read : Sent → Output | .same y => y | .locks x => .responseShares fun a => (x a).map (·, 0) | .response _ => .done

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- The rule for Graupel, and the scheme that it gives. -/
abbrev rule : Rule (Graupel.scheme F T N) := ⟨Store, Ask, Sent, ⟨fun _ => 0, fun _ _ => none⟩, sent, keep, serve, read⟩
abbrev scheme := (rule F T N).scheme
/-- Static corruption of fewer than T parties, at most 2 ^ 64 blocks and 2 ^ 60 attempts. Requests and orders have no cap. -/
def model : Model (scheme F T N) := (rule F T N).model (Graupel.model F T N)
/-- The chance that A reaches a goal of Graupel's game, with the parties of C corrupt. -/
def success (win : Goal (Graupel.scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C ((rule F T N).goal win) A
/-- A forgery on a message that does not count as signed at the given moment. -/
def forge (moment : Moment) := success F T N (goal F T N moment)
/-- One signature more than there are attempts, accepted or not, whose locks all honest signers sent. -/
def forgeMore := success F T N ((Graupel.model F T N).oneMore (answered F T N))
/-- A signature whose commitment hash no such attempt picked, or two signatures with one hash. -/
def forgeStrong := success F T N fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))

/-! ## The two moments, written out on the new log -/
/-- In one run on the request to sign r, party c opened on the view y.1, answered the openers y.2.1, and sent its locks
on the values y.2.2 for one attempt or more. -/
def Locked (w : Log (scheme F T N)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party)
    (r : Request types) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.inl (.openers y.2.1))) (.same (.valueShares x)) [] ∈ w.events ∧
  .step c run (.inr (.inl (.values y.2.2))) (.locks x') [] ∈ w.events
/-- The chance of a valid signature on a message that does not count as signed. It counts as signed if, for one request
to sign r and one y, did w y c r holds for each honest signer c, the parties c for which it holds reach T together with
the corrupt parties, and each honest party that opened on r is a signer (TS-UF-4 in the common game). -/
def forgeAt {β : Type} (did : Log (scheme F T N) → β → Party → Request types → Prop) (C : Finset Party)
    (A : Threshold.Adversary (scheme F T N) (Forgery types)) : ℝ := (model F T N).adv (.random Oracle.dist) C
  ((model F T N).forged 4 fun w f => ∀ y, (model F T N).New w (did w y) true 4 f) A
/-- The counts through Graupel's log agree with these counts on the new log. The first moment is the release of the
openers, and the second is the message with the locks. Request/Carried/Statement writes out the one-more and strong goals. They read the
last message through Graupel.Finished alone, and at the end of each play this is Locked. -/
def WrittenOut : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ A, forge F T N .opened C A = forgeAt F T N Log.Released C A ∧
    forge F T N .answered C A = forgeAt F T N (Locked F T N) C A) ∧
  ∀ α (A : Threshold.Adversary (scheme F T N) α),
    Leaves (fun r => Finished F T N ((rule F T N).log r.2.log) = Locked F T N r.2.log) ((model F T N).play C A)

/-! ## What the store does -/
/-- The reply to a request for attempt a of the batch rid. -/
def reply (rid : Digest) (a : Attempt) (s : Store) : Sent := (serve (.response rid a) s).1
/-- Step W3 sends the lock alone, and keeps the share under the run's batch and view. Now take any store that holds the
share z of attempt a of the batch rid, with a view. A request gives z once. The share is dropped by an order that names
the view and by the next opening of the batch. It stays as it is after an order for another view, an opening of another
batch, a request for another attempt, a step W3 on other attempts or on another batch, and each other step. A request
for a share that is not held is refused and changes nothing. The first store is empty, and a share enters a store in step
W3 alone. -/
def Keeps : Prop :=
  (∀ run x y a u z (s : Store), y a = some (u, z) → (∃ L, sent (.responseShares y) = .locks L ∧ L a = some u) ∧
    (keep run x (.responseShares y) s).held (s.session run).1 a = some ((s.session run).2, z)) ∧
  (∀ rid a view z (s : Store), s.held rid a = some (view, z) →
    reply rid a s = .response z ∧ (serve (.response rid a) s).2.held rid a = none ∧
    (∀ view', (serve (.abandon view') s).2.held rid a = if view' = view then none else some (view, z)) ∧
    (∀ rid' run h S msg I view' m g, (keep run (.inl (.sign ⟨h, S, msg, .inr (rid', I)⟩)) (.openers view' m g) s).held rid a =
      if rid' = rid then none else some (view, z)) ∧
    (∀ rid' a', (rid', a') ≠ (rid, a) → (serve (.response rid' a') s).2.held rid a = some (view, z)) ∧
    (∀ run x y, y a = none ∨ (s.session run).1 ≠ rid → (keep run x (.responseShares y) s).held rid a = some (view, z)) ∧
    ∀ run x y, (∀ v m g, y ≠ .openers v m g) → (∀ l, y ≠ .responseShares l) → (keep run x y s).held rid a = some (view, z)) ∧
  (∀ rid a (s : Store), s.held rid a = none → serve (.response rid a) s = (.same .refused, s)) ∧
  (∀ (E : Evaluator) (F : Primitives E) T N rid a, (rule F T N).empty.held rid a = none) ∧
  ∀ rid a (s : Store), s.held rid a = none → (∀ x, (serve x s).2.held rid a = none) ∧ ∀ run x y,
    (keep run x y s).held rid a = none ∨ ∃ z, y = .responseShares z ∧ (z a).isSome ∧ rid = (s.session run).1
/-- The field session names the batch and the view of each run that has opened, and the batch of each run after step W2. -/
def Tracks (s : State E × Store) : Prop := ∀ run, match s.1.run run with
  | .opened _ rid view .. => s.2.session run = (rid, view)
  | .told _ rid .. => (s.2.session run).1 = rid
  | _ => True
/-- The run has opened and has not ended. -/
def Signing : Run E → Prop | .opened .. | .told .. => True | _ => False
/-- Shares are kept under the batch and the view of step W1 of their run. At the start no run is signing. A run begins to
sign only by step W1 on a request to sign, and its entry then names the batch of that request and the view that the step
sends. A step leaves the entry of each signing run as it is. Only a signing run sends locks, and it then keeps one share
for each lock under its entry. Tracks holds throughout. -/
def Filed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  Leaves (fun d => ∀ i, Tracks (d.2.1 i) ∧ ∀ r, ¬ Signing ((d.2.1 i).1.run r)) (scheme F T N).setup ∧
  ∀ i run x s, Tracks s → Leaves (fun y => Tracks y.2 ∧
    (∀ r, Signing (y.2.1.run r) → Signing (s.1.run r) ∨ r = run ∧ ∃ q rid I view m g, x = .inl (.sign q) ∧
      q.aux = .inr (rid, I) ∧ y.1.1 = .same (.openers view m g) ∧ y.2.2.session r = (rid, view)) ∧
    (∀ r, Signing (s.1.run r) → y.2.2.session r = s.2.session r) ∧
    ∀ L, y.1.1 = .locks L → Signing (s.1.run run) ∧ ∀ a, (L a).isSome →
      ∃ z, y.2.2.held (s.2.session run).1 a = some ((s.2.session run).2, z)) ((scheme F T N).step i run x () s)
end Graupel.OnRequest
