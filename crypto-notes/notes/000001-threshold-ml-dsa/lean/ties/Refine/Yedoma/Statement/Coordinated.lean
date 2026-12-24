import Refine.Yedoma.Statement.Coordinator
import Refine.Yedoma.Statement.BatchSafe
/-! # No message makes the coordinator panic -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open Refine.SeedEngine (Words64)
variable [X : Engine] (E : Sight)

/-- The relay of a run stands before the round after the last one that the program has read. -/
def Live.Good (l : Live) : Prop := l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length = l.script.tries.length ∧
  ∃ m R, l.script.Good E m ∧ R < 256 ∧ E.Relays l.relay m R (l.script.done + 1)
/-- The invariant. A run in work is one on the message. -/
structure Coordinator.Good (c : Coordinator) : Prop where
  key : c.p.Valid ∧ c.p.Fits c.terms
  books : c.books.Sound c.p ∧ c.books.Apart
  work : ∀ w ∈ c.work, w.2.Sized c.p ∧ ∀ x ∈ w.1, x.Good E w.2
  live : ∀ l ∈ c.live, l.Good E ∧ c.books.message = some (l.request.mu, l.request.message)

/-- A call of the library, or a change of the public fields at_once, ahead and counts. -/
inductive Call
  | choose (online approvers : U32) | ask | request (n : Usize) (m : Coordinator.Messages) | batch (m : Coordinator.Messages) | fail
  | discard | abandon | begin (ctx message : Slice U8) | resume | round (m : Coordinator.Messages)
  | fields (atOnce : Usize) (ahead : Bool) (counts : coordinator.Counts)
/-- The state after the step, and after the call of the code. -/
def Call.move (c : Coordinator) : Call → Option Coordinator
  | choose a b => (c.choose a b).2
  | ask => c.ask.2
  | request n m => (Coordinator.request n.val (owned m.val) c).map (·.2)
  | batch m => (Coordinator.batch m c).map (·.2)
  | fail => c.fail
  | discard => c.discard
  | abandon => c.close true
  | begin ctx message => (Coordinator.begin (bytes ctx.val) (bytes message.val) c).map (·.2)
  | resume => (Coordinator.start false c).map (·.2)
  | round m => (Coordinator.round m c).map (·.2)
  | fields n ahead counts => some { c with books := { c.books with atOnce := n.val, ahead, counts := .of counts } }
def Call.call (x : coordinator.Coordinator) : Call → Result coordinator.Coordinator
  | choose a b => (·.2) <$> x.choose a b
  | ask => (·.2) <$> x.ask
  | request n m => (·.2) <$> x.request n m
  | batch m => (·.2) <$> x.batch m
  | fail => x.fail
  | discard => x.discard
  | abandon => x.abandon
  | begin ctx message => (·.2) <$> x.begin ctx message
  | resume => (·.2) <$> x.resume
  | round m => (·.2) <$> x.round m
  | fields n ahead counts => .ok { x with at_once := n, ahead, counts }
/-- A caller does not raise the counts. -/
def Call.Fair (c : Coordinator) : Call → Prop
  | fields _ _ counts => (Used.of counts).top ≤ c.books.counts.top
  | _ => True

/-- **Under the laws, each step returns on all bytes**, keeps the invariant, and adds at most 256 names to the lists and 256 to a count.
The invariant gives the premise of the claim that the code follows, while lists and counts lie under their caps. -/
def CoordinatorReturns : Prop := ∀ [Engine] E, Laws E →
  (∀ G t setup U online approvers c, Coordinator.new G t setup U online approvers = .ok c → c.Good E) ∧
  ∀ c : Coordinator, c.Good E → (c.books.Small → c.Tidy) ∧ ∀ a : Call, a.Fair c → ∃ c' ∈ a.move c, c'.Good E ∧ c.books.Adds c'.books 256

/-- The states of the code and of the specification after new and k fair calls. -/
inductive Served : ℕ → coordinator.Coordinator → Coordinator → Prop
  | new {g G t setup U a b x c} : IsGroup g G → coordinator.Coordinator.new g t setup U a b = .ok (.Ok x) →
      Coordinator.new G t setup U a b = .ok c → Served 0 x c
  | call {k x c a x' c'} : Served k x c → Call.Fair c a → a.call x = .ok x' → a.move c = some c' → Served (k + 1) x' c'
/-- **A coordinator.** After new and under 2^40 fair calls, no call panics on any bytes, and its next state is that of the step. The
premises of CoordinatorFollows hold, which gives the answers. -/
def CoordinatorRuns : Prop := Words64 → ∀ [Engine] E, Laws E → ∀ k x c, Served k x c → k < 2 ^ 40 →
  IsCoordinator x c ∧ c.Tidy ∧ ∀ a : Call, a.Fair c → ∃ c' ∈ a.move c, a.call x ⦃ x' => IsCoordinator x' c' ⦄

/-- **A signature is one on the message of begin.** begin notes μ and the digest of its message, each other call keeps this pair or drops
it, and under the invariant a signature passes Verify for each message with the noted pair. No claim says that a run ends with one. -/
def SignsBegun : Prop := ∀ [Engine] (c : Coordinator),
  (∀ a : Call, ∀ c' ∈ a.move c, c'.group = c.group ∧ match a with
    | .begin ctx message => c'.books.message = (digests c.group (bytes ctx.val) (bytes message.val)).or c.books.message
    | _ => c'.books.message = c.books.message ∨ c'.books.message = none) ∧
  ∀ E, c.Good E → ∀ m σ c', Coordinator.round m c = some (.ok (.signed σ), c') → ∃ d ∈ c.books.message, ∀ ctx message,
    digests c.group ctx message = some d → Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.group.pk message σ ctx = some (some true)

end Refine.Yedoma
