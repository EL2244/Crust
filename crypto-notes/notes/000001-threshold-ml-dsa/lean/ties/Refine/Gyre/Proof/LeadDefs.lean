import Refine.Gyre.Proof.LeadTidy
import Refine.Gyre.Proof.ShadowProg
/-! # The relation between a Rust coordinator and the coordinator of the specification -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)

abbrev Str := alloc.vec.Vec U8
def entry (e : coordinator.Entry) : Party.Entry := ⟨bytes e.common.val, strings e.own, e.replies.val.map (·.map (bytes ·.val))⟩
def side : coordinator.Side → Party.Side | .None => .none | .Attest => .attest | .Again => .again
def mode : Stage → Party.Mode
  | .Dealing => .dealing | .Answers => .answers | .Votes => .votes | .Seeds => .seeds | .Over => .over | _ => .running
/-- Answers and replies, as the specification reads them. -/
def said (l : List (U32 × Str)) : Party.Answers := l.map fun a => (a.1.val, bytes a.2.val)
def heard (l : List (U32 × Option Str)) : List (ℕ × Option Bytes) := l.map fun a => (a.1.val, a.2.map (bytes ·.val))
/-- The name and the `f` that the book holds, which no call of a batch changes. The lemmas on the coordinator hold for each such pair. -/
class OfRecord where (record : Array U8 64#usize) (f : Usize)
instance (priority := low) : OfRecord := ⟨Array.repeat 64#usize 0#u8, 0#usize⟩
variable [ofRecord : OfRecord]
/-- Field by field, apart from the program. -/
structure Mirrors (c : Coordinator) (d : Party.Lead) : Prop where
  (attempts : c.first.val ≤ c.d.val.length ∧ c.d.val.length ≤ 64)
  (task : TaskIs c.task d.task) (book : book c.book = d.book) (batch : BatchIs c.shape d.batch) (newcomers : c.newcomers.val = d.newcomers)
  (members : nats c.members.val = d.members) (headers : strings c.headers = d.headers) (seals : strings c.seals = d.seals)
  (objections : nats c.objections.val = d.objections.map codeOf) (log : c.log.val.map entry = d.log)
  (seen : nats c.seen.val = d.seen) (sent : nats c.sent.val = d.sent) (away : c.away.val = d.away) (behind : c.behind.val = d.behind)
  (view : bytes c.view.val = d.view) (idle : bytes c.idle_view.val = d.idle.1) (side : side c.side = d.side)
  (lacking : nats c.lacking.val = d.lacking) (held : said c.held.val = d.held)
  (vouched : c.vouched.entry.val = d.vouched.1 ∧ nats c.vouched.senders.val = d.vouched.2.1.map (·.1) ∧
    c.vouched.statements.val.map (bytes ·.val) = d.vouched.2.1.map (·.2) ∧ c.vouched.at.val = d.vouched.2.2)
  (mode : mode c.stage = d.mode) (sums : Holds c.sums.val d.sums) (request : RequestIs c.request d.request) (tried : c.tried.val = d.tried)
  (gifts : nats c.givers.val = d.gifts.map (·.1) ∧ strings c.gifts = d.gifts.map (·.2)) 
  (record : (c.book.record = OfRecord.record ∧ c.book.f = OfRecord.f) ∧ c.book.f = c.task.committee.f)
variable [Ext] (O : Party.Oracles)
def Summing (s : Stage) : Prop := s = .Products ∨ s = .Folding ∨ s = .Last
def Asking (c : Coordinator) : Prop := c.stage = .EchoUse ∧ c.task.kind = .Sign
def Past (c : Coordinator) : Prop := ¬ (c.stage = .Dealing ∨ c.stage = .Products ∨ c.stage = .EchoView ∧ c.task.kind = .Reshare)
/-- **The invariant.** -/
structure CInv (c : Coordinator) (d : Party.Lead) : Prop where
  (is : Mirrors c d) (tidy : Tidy O d (Summing c.stage) (Asking c) (Past c)) (prog : Prog c d)
/-- What a handler of the answers `a` starts from. -/
structure Takes (c : Coordinator) (d : Party.Lead) (a : Slice (U32 × Str)) : Prop where
  (is : Mirrors c d) (starts : Sorted O d (said a.val) (Summing c.stage) (Asking c) (Past c)) (prog : Prog c d) (room : Room d)
/-- A call ends as the specification's step `s`. -/
def Done (s : Party.Event × Party.Lead) (e : coordinator.Event) (c : Coordinator) : Prop := EventIs e s.1 ∧ CInv O c s.2
/-- The call leaves the program and the stage as they are. -/
def Keeps (c c' : Coordinator) : Prop := core c' = core c ∧ c'.stage = c.stage
/-- The kind of the statement that members make at a stage, and in the specification. -/
def kindOf : Stage → ℕ | .EchoView => 1 | .Ends => 2 | .EchoUse => 3 | .First => 4 | .Second => 5 | .Third => 6 | _ => 7
def leadKind (d : Party.Lead) : ℕ := if ¬ d.mode matches .running then 7 else match d.plan with
  | .echo _ => if d.locked then 3 else 1
  | _ => if d.locked then 3 + d.shown else 2
/-- Tags are noted for the parts `own` of the next message. -/
structure Noting (d : Party.Lead) (own : List Bytes) : Prop extends Firm O d where
  (side : d.side = .none) (noGifts : d.gifts = []) (tested : Tested' d) (next : d.vouched.1 = d.log.length)
  (parts : own.length = d.members.length ∧ ∀ b ∈ own, d.vouched.2.2 ≤ b.length)
/-- The sums of a round go out. -/
def Announces : Prop := ∀ c d v k, Mirrors c d → Open O d → Prog c d → Summing c.stage → d.plan = .sum v k → 2 * d.batch.f < d.steady.length →
  d.log.length < 2 ^ 57 → Coordinator.announce c ⦃ e c' => Done O (d.announce O k) e c' ⦄
omit O
theorem Keeps.refl (c : Coordinator) : Keeps c c := ⟨rfl, rfl⟩
theorem Keeps.trans {a b c : Coordinator} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem Keeps.task {a b : Coordinator} (h : Keeps a b) : b.task = a.task := congrArg Core.task h.1
theorem Prog.keeps {c c' d d'} (h : Prog c d) (k : Keeps c c') (e : node d' = node d) : Prog c' d' := by
  unfold Prog at *; rwa [k.1, k.2, e]
theorem Noted.node {d d'} (h : Noted d d') : node d' = node d := by rw [h.rest]; rfl
theorem Filed.node {d d'} (h : Filed d d') : node d' = node d := by rw [h.rest]; rfl
theorem Room.log {d : Party.Lead} (h : Room d) : d.log.length < 2 ^ 57 := by
  have : ∀ l : List Party.Entry, 8 * l.length ≤ (l.map fun e => 8 + e.common.length + (e.own.map List.length).sum).sum := fun l => by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := this d.log; have := h.1
  omega
theorem Room.noted {d d' : Party.Lead} (h : Room d) (n : Noted d d') : Room d' := by
  refine ⟨?_, by rw [n.rest]; exact h.2⟩
  have := congrArg (fun l => (l.map fun x : Bytes × List Bytes × ℕ => 8 + x.1.length + (x.2.1.map List.length).sum).sum) n.log
  simp only [List.map_map, Function.comp_def] at this
  exact this ▸ h.1
end Refine.Gyre
