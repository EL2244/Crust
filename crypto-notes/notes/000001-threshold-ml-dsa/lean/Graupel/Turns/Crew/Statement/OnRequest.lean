import Graupel.Turns.Crew.Statement.Claim
import Graupel.Turns.Request.Statement.Claim
/-! # Graupel by turns with the response on request

This is form 0 with the response on request. In the last round a member sends its
locks alone and keeps its masked shares of z. The store, the request for one share and the order to abandon are those of
Graupel/Turns/Request/Statement/Scheme, and a first online round that passes its tests drops the kept shares of its batch.

A new first online round and an order to abandon drop kept shares alone, and they end no open run. So a run that is still open can go on to its last
round, and a batch can hold shares of several views.

The game, the caps and both counts are those of the whole form, read on the new log, where the message with the locks
stands for the last message. So at the second count an approved message is signed once each honest member has sent its
locks, on an attempt that was accepted or not, on a true value or not, and also if no share of z ever leaves. No claim
counts at the release of a share. The bound is for classical adversaries, and M leaves out requests and orders. The
bound would hold for any rule on keeping and dropping (Graupel.OnRequest.Relays), so a drop earns no guarantee here.
Filed and Keeps state what the store does. The relay keeps a share of 4,960 bytes with its view for each member and
attempt that was not yet asked for or dropped, and two digests for each member and signing run. No claim counts this
memory, the relay's work on requests and orders, or any time. -/
noncomputable section
namespace Graupel.Turns.Crew.Held
open Classical Finset Function Common Common.Threshold
open Graupel.OnRequest (Rule Store Ask Sent Tracks Signing Lifts serve)

/-- The last message is cut to its locks. -/
def sent : Output → Output ⊕ Sent | .other (.responseShares x) => .inr (OnRequest.sent (.responseShares x)) | y => .inl y
/-- The first online round notes the batch and the view of the run, and the last round keeps its shares of z. -/
def keep (run : ℕ) : Command types ⊕ Graupel.Input → Output → Store → Store
  | .inl c, .openers view .., s => (asked c).elim s fun y => s.opened run y.2.2.1 view
  | _, .other (.responseShares x), s => s.filed run x
  | _, _, s => s
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) {α : Type}
abbrev rule : Rule (scheme F Z) := ⟨Store, Ask, Output ⊕ Sent, ⟨fun _ => 0, fun _ _ => none⟩, sent, keep,
  fun a s => (.inr (serve a s).1, (serve a s).2), Sum.elim id fun y => .other (OnRequest.read y)⟩
abbrev Player (α : Type) := Threshold.Adversary (rule F Z).scheme α
/-- The chance that A reaches a goal of the whole form. -/
def chance (win : Goal (scheme F Z) α) (C : Finset Party) (A : Player F Z α) : ℝ :=
  ((rule F Z).model (model F Z)).adv (.random Oracle.dist) C ((rule F Z).goal win) A
/-- The adversary against the whole form, which keeps the shares of z and answers requests and orders itself. -/
def relay (A : Player F Z α) : Adversary F Z α := (rule F Z).relay.run A
/-- A makes at most qH oracle calls and sends at most M messages, beside requests for a share and orders. -/
def Bounded (A : Player F Z α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (rule F Z).isMessage (A x) M
/-- The relay has the chance of A at both counts and for the event barred, with no more oracle calls or messages. So the
claims Approvals and FromGraupel hold for this form, read at the relay. The relay also lifts to a quantum program, for
which the whole form has no bound. -/
def Transfers : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C,
  (∀ moment A, chance F Z (goal F Z moment) C A = Crew.chance F Z (goal F Z moment) C (relay F Z A)) ∧
  (∀ A, chance F Z (barred F Z) C A = Crew.chance F Z (barred F Z) C (relay F Z A)) ∧
  (∀ α (A : Player F Z α) qH M, Bounded F Z A qH M → Crew.Bounded F Z (relay F Z A) qH M) ∧
  ∀ α, Lifts ((rule F Z).relay (α := α))
/-- The bound of Graupel.Turns.Crew.Unforgeable, for the form on request. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ)
  (A : Player F Z (Forgery types)) (qH M : ℕ), Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  Bounded F Z A qH M → let A' := relay F Z A; let B := wrapped F Z C A'; let G := F.toPrimitives; let t := Z.f + 1
  chance F Z (goal F Z moment) C A ≤ bound (calls (qH + 2 ^ 15 * (M + 1)) M) ε
    (advPrfs F Z C (goal F Z moment) A' + advCollision F Z C A' + search qH M + 2 * advPrf G t Z.N C B .answered +
      Graupel.advCollision G t Z.N C B)
    (LastMessage.machinery G t Z.N C B) (2 ^ (1.21 : ℝ) * LastMessage.advForgery G t Z.N C B)
/-- After the locks, ask for each share of the run's batch and join the answers to the locks, as for Graupel, whose store
does not read its two sizes. -/
def askAll : (rule F Z).Recall := let V := OnRequest.askAll F.toPrimitives 0 0
  ⟨fun run y s => y.elim (fun _ => []) (V.asks run · s), fun y l => y.elim id fun y => .other (V.join y (l.filterMap Sum.getRight?))⟩
/-- The adversary against the form on request that runs A and asks for each share at once. -/
def atOnce (A : Adversary F Z α) : Player F Z α := (askAll F Z).atOnce.run A
/-- The goal does not read the shares of z in the log. It may read the adversary's output and the parties' states. -/
def Blind (win : Goal (scheme F Z) α) : Prop := ∀ a g, win a { g with log := (rule F Z).cut g.log } = win a g
/-- The converse. Each adversary against the whole form keeps its chance at each such goal if it asks for each share at
once. Both counts and the event barred are such goals. It makes no more oracle calls, it sends at most 57 times as many
messages with the requests counted, and it lifts to a quantum program. A coordinator that asks only when the summed lock
shows a pass is not covered. -/
def Converse : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C,
  (∀ α win (A : Adversary F Z α), Blind F Z win → chance F Z win C (atOnce F Z A) = Crew.chance F Z win C A) ∧
  ((∀ moment, Blind F Z (goal F Z moment)) ∧ Blind F Z (barred F Z)) ∧
  (∀ α (A : Adversary F Z α) qH M, Crew.Bounded F Z A qH M →
    ∀ x, Law.Calls Move.isOracle (atOnce F Z A x) qH ∧ Law.Calls (!Move.isOracle ·) (atOnce F Z A x) (57 * M)) ∧
  ∀ α, Lifts ((askAll F Z).atOnce (α := α))
/-- Shares are kept under the batch and the view of the first online round of their run. At the start no run is signing
and no share is kept. A run begins to sign only by a first online round, of a signer or a helper. Its entry then names the
batch of the command and the view that the step sends, and no share of this batch is kept. A step leaves the entry of each
signing run as it is. Only a signing run sends locks, and it then keeps one share for each lock under its entry. No share
is kept in any other way, so a request before the lock is refused. Tracks holds throughout. -/
def Filed : Prop := ∀ (E : Evaluator) (F : Primitives E) Z,
  Leaves (fun d => ∀ i, Tracks (d.2.1 i) ∧ (∀ r, ¬ Signing ((d.2.1 i).1.run r)) ∧ ∀ rid a, (d.2.1 i).2.held rid a = none)
    (rule F Z).scheme.setup ∧
  ∀ i run x s, Tracks s → Leaves (fun y => Tracks y.2 ∧
    (∀ r, Signing (y.2.1.run r) → Signing (s.1.run r) ∨ r = run ∧ ∃ c S msg rid I view crew m g, x = .inl c ∧
      asked c = some (S, msg, rid, I) ∧ y.1.1 = .inl (.openers view crew m g) ∧ y.2.2.session r = (rid, view) ∧
      ∀ a, y.2.2.held rid a = none) ∧
    (∀ r, Signing (s.1.run r) → y.2.2.session r = s.2.session r) ∧
    (∀ L, y.1.1 = .inr (.locks L) → Signing (s.1.run run) ∧ ∀ a, (L a).isSome →
      ∃ z, y.2.2.held (s.2.session run).1 a = some ((s.2.session run).2, z)) ∧
    ∀ rid a v, y.2.2.held rid a = some v → s.2.held rid a = some v ∨
      ∃ L, y.1.1 = .inr (.locks L) ∧ (L a).isSome ∧ rid = (s.2.session run).1) ((rule F Z).scheme.step i run x () s)
/-- The last round sends the lock alone, and keeps the share under the run's entry. Now take any store that holds the share
z of attempt a of the batch rid, with a view. A request gives z once. The share is dropped by an order that names the view
and by the next first online round on the batch. It stays as it is after an order for another view, a first online round
on another batch, a request for another attempt, and a last round on other attempts or on another batch. Each other step
leaves the store as it is, and so does a request for a share that is not held, which is refused. -/
def Keeps : Prop :=
  (∀ run x y a u z (s : Store), y a = some (u, z) → (∃ L, sent (.other (.responseShares y)) = .inr (.locks L) ∧ L a = some u) ∧
    (keep run x (.other (.responseShares y)) s).held (s.session run).1 a = some ((s.session run).2, z)) ∧
  (∀ rid a view z (s : Store), s.held rid a = some (view, z) →
    (serve (.response rid a) s).1 = .response z ∧ (serve (.response rid a) s).2.held rid a = none ∧
    (∀ view', (serve (.abandon view') s).2.held rid a = if view' = view then none else some (view, z)) ∧
    (∀ run c S msg rid' I view' crew m g, asked c = some (S, msg, rid', I) →
      (keep run (.inl c) (.openers view' crew m g) s).held rid a = if rid' = rid then none else some (view, z)) ∧
    (∀ rid' a', (rid', a') ≠ (rid, a) → (serve (.response rid' a') s).2.held rid a = some (view, z)) ∧
    ∀ run x y, y a = none ∨ (s.session run).1 ≠ rid → (keep run x (.other (.responseShares y)) s).held rid a = some (view, z)) ∧
  (∀ run x o s, (∀ view crew m g, o ≠ .openers view crew m g) → (∀ y, o ≠ .other (.responseShares y)) → keep run x o s = s) ∧
  ∀ rid a (s : Store), s.held rid a = none → serve (.response rid a) s = (.same .refused, s)
end Graupel.Turns.Crew.Held
