import Refine.ChainLocked.Spec.Forms
import Refine.Freshet.Statement.Prepare.Coordinator
/-! # The messages of the preparation: pieces, their joining and their pace -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open Refine.Freshet.Spec (be numberAt)
open Refine.Freshet.Prepare (Group)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps

/-- The first bytes of the term's domain, the epoch, the try, the kind, and the member whose parcel is repaired. -/
structure Head where (term : Bytes) (epoch attempt kind about : ℕ)
/-- The piece of a body that begins at place a: 27 bytes of head, and up to 32,768 of data. -/
def Head.piece (h : Head) (body : Bytes) (a : ℕ) : Bytes :=
  h.term ++ be 8 h.epoch ++ le 1 h.attempt ++ le 1 h.kind ++ le 1 h.about ++ be 4 body.length ++ be 4 a ++ cut body a 32768
/-- A piece: its head, the whole length, its place and its data. -/
structure Piece where (head : Head) (total place : ℕ) (data : Bytes)
/-- The place is a multiple of the size of a piece inside the message, and the data fill it. -/
def Piece.Whole (x : Piece) : Prop :=
  32768 ∣ x.place ∧ (x.place < x.total ∨ x.place = 0) ∧ x.data.length = min (x.total - x.place) 32768
def readPiece (m : Bytes) : Option Piece :=
  let x : Piece := ⟨⟨m.take 8, numberAt m 8 8, m[16]!.val, m[17]!.val, m[18]!.val⟩, numberAt m 19 4, numberAt m 23 4, m.drop 27⟩
  if 27 ≤ m.length ∧ x.Whole then some x else none

/-- The greatest length of a message of each kind. Requests have kinds below 16, and a reply has the kind of its request plus 16. -/
def longest (g : Group) (sh : Refine.Freshet.Prepare.Shape) (kind : ℕ) : ℕ :=
  let n := g.s.n; let f := g.s.f
  let packed (values : ℕ) := (23 * values + 7) / 8
  let parcel := 1568 + packed (sh.low g + sh.high g)
  match kind with
  | 1 => 64 * n
  | 2 => n * (1 + g.shownJoinLen)
  | 3 => 48 * n
  | 5 | 6 | 9 => 32 * (n + 1)
  | 8 => 4416 * sh.keys + 2 * n
  | 10 => 51 * (f + 1) * sh.keys + 774 * sh.views
  | 12 | 32 => sh.frontLen g + parcel
  | 17 => 1568 * n + 3309
  | 18 => sh.frontLen g + sh.listedAt g (sh.lots g)
  | 20 => n + f * (64 + parcel)
  | 22 => packed (n * (sh.opened + 2))
  | 23 => n * sh.showingLen g
  | 25 => packed (17 * ((f + 1) * sh.keys + n))
  | 27 => parcel
  | 33 => packed (36 * sh.views) + 32
  | 34 => 64 + sh.bytes.length + 1952 * sh.keys + g.s.listLen g.s.t
  | kind => if kind < 16 then n else max 3309 (32 * n)

/-! ## Joining -/

/-- A long message that is arriving, with the pieces that came by their places. -/
structure Partial where (head : Head) (total : ℕ) (pieces : List (ℕ × Bytes))
/-- The messages that arrive from one peer, by kind and the member that they are about. -/
abbrev Arrivals := ℕ × ℕ → Option Partial
/-- A message of one piece passes at once. Any other piece joins the pieces of its message, and drops those of another message of its kind about the same
member. The message is whole when each
place has a piece. -/
def Arrivals.take (A : Arrivals) (x : Piece) : Option Bytes × Arrivals :=
  if x.total = x.data.length then (some x.data, A) else
  let k := (x.head.kind, x.head.about)
  let pieces := put ((((A k).filter fun p => p.head = x.head ∧ p.total = x.total).map (·.pieces)).getD []) x.place x.data
  if pieces.length = (x.total + 32767) / 32768 then (some (pieces.flatMap (·.2)), Function.update A k none)
  else (none, Function.update A k (some ⟨x.head, x.total, pieces⟩))

/-! ## Sending -/

/-- A message with the place of its next piece. -/
structure Waiting where (head : Head) (body : Bytes) (place : ℕ)
/-- The queue of a member, and the time of the first refusal in a row. -/
structure Lane where (queue : List Waiting) (refused : Option ℕ)
instance : Inhabited Lane := ⟨⟨[], none⟩⟩
structure Pipe where (lanes : List Lane) (credit pumped next : ℕ)
namespace Pipe
variable (p : Pipe)
def put (i : ℕ) (h : Head) (body : Bytes) : Pipe :=
  let lanes := p.lanes ++ .replicate (i + 1 - p.lanes.length) default
  { p with lanes := lanes.set i { lanes[i]! with queue := lanes[i]!.queue ++ [⟨h, body, 0⟩] } }
/-- A refusal ends with its queue. -/
def retain (keep : Head → Bool) : Pipe :=
  { p with lanes := p.lanes.map fun l => let q := l.queue.filter (keep ·.head); ⟨q, if q = [] then none else l.refused⟩ }
def IsEmpty : Prop := ∀ l ∈ p.lanes, l.queue = []
def backlog : ℕ := (p.lanes.map fun l => (l.queue.map fun w => w.body.length - w.place).sum).sum
/-- The network, with its state of type σ, takes a piece for a member or refuses it. -/
abbrev Net (σ : Type) := σ → ℕ → Bytes → Bool × σ
variable {σ : Type} (send : Net σ) (now wait : ℕ)
/-- The turn of member i: whether a piece left, or none if the credit does not cover it. A piece that leaves is paid and ends
the refusals. After wait milliseconds of refusals the queue is dropped. -/
def turn (s : σ) (i : ℕ) : Option Bool × Pipe × σ :=
  match p.lanes[i]!.queue with
  | [] => (some false, p, s)
  | w :: rest =>
    let piece := w.head.piece w.body w.place
    if p.credit < piece.length then (none, p, s) else
    let first := p.lanes[i]!.refused.getD now
    let lane : Lane :=
      if (send s i piece).1 then ⟨if w.place + 32768 < w.body.length then { w with place := w.place + 32768 } :: rest else rest, none⟩
      else if first + wait < now then ⟨[], none⟩ else ⟨w :: rest, some first⟩
    (some (send s i piece).1,
      { p with lanes := p.lanes.set i lane, credit := if (send s i piece).1 then p.credit - piece.length else p.credit }, (send s i piece).2)
/-- Turns go round from the member next on, until the credit does not cover a piece or all members in a row have sent nothing. -/
inductive Turns : ℕ → Pipe × σ → Pipe × σ → Prop
  | idle {idle x} : x.1.lanes.length ≤ idle → Turns idle x x
  | spent {idle p s y} : idle < p.lanes.length → p.turn send now wait s (p.next % p.lanes.length) = (none, y) → Turns idle (p, s) y
  | more {idle p s left q t y} : idle < p.lanes.length → p.turn send now wait s (p.next % p.lanes.length) = (some left, q, t) →
      Turns (if left then 0 else idle + 1) ({ q with next := p.next % p.lanes.length + 1 }, t) y → Turns idle (p, s) y
/-- The credit grows by rate bytes a millisecond, up to four milliseconds and one piece. -/
def gain (rate : ℕ) : Pipe :=
  let top := 2 ^ 64 - 1
  { p with credit := min (min (p.credit + min (rate * (now - p.pumped)) top) top) (min (min (rate * 4) top + 32795) top), pumped := now }
end Pipe

end Refine.ChainLocked.Spec
