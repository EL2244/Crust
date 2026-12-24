import Refine.ChainDesk.Spec.Heard
import Refine.ChainStreams.Properties
/-! # The data that a node holds, who may draw it, and what the node signs for

The kinds of names are 0 for a head, 1 for a part, 2 for a bundle, 3 for a table, 4 for keys and 5 for a block, and 8
more for a fragment. -/
noncomputable section
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Roots Post Place Entry Parties Dig Fits partOf maxPart Bundles rank)

def named (kind : ℕ) (d : Dig) : Name := toLex (kind, List.ofFn d)
def _root_.Refine.ChainStreams.Spec.Name.digest (n : Name) : Bytes := (ofLex n).2
/-- The fragment of a piece. -/
def _root_.Refine.ChainStreams.Spec.Name.shard (n : Name) : Name := n.as (n.kind ||| 8)
def _root_.Refine.ChainStreams.Spec.Name.IsShard (n : Name) : Prop := n.kind &&& 8 ≠ 0
/-- Bytes as the numbers that the board's specification reads. -/
def nums (b : Bytes) : List ℕ := b.map (·.val)
/-- The parties of a set, rising. -/
def members (S : Parties) : List ℕ := (List.range' 1 128).filter (· ∈ S)
/-- The posts of a round with their senders, rising. -/
def placed (posts : ℕ → Option Place) : List (ℕ × Place) := (List.range' 1 128).filterMap fun j => (posts j).map (j, ·)

/-- The bytes, the round or epoch from which they are kept, and the node's own fragment once it is made. -/
structure Piece where
  bytes : Bytes
  since : ℕ
  fragment : Option Bytes := none

/-- The round, the sender and the digest of a show. -/
abbrev Shown := ℕ ×ₗ ℕ ×ₗ Bytes
def shown (round sender : ℕ) (d : Dig) : Shown := toLex (round, toLex (sender, List.ofFn d))

structure Shelf (P : Type) where
  pieces : List (Name × Piece) := []
  /-- The readers of each stream of the session, and the last round that named them. -/
  readers : List (Name × Parties × ℕ) := []
  voted : List (Bytes × List P) := []
  /-- Bundles under test, passed or failed, and how often these were cleared. -/
  bundles : List (Shown × Option Bool) := []
  turn : ℕ := 0
  streams : Streams P := {}

/-- A bundle that goes to its test. -/
structure Test where
  key : Shown
  turn : ℕ
  (bundle signed : Bytes)
  owed : Parties
  (most size : ℕ)
/-- The bundle has the size of the show and holds just these parts, which are those that are owed. -/
def Test.Passes (part : List ℕ → Dig) (t : Test) (parts : List (List ℕ)) : Prop :=
  t.bundle.length = t.size ∧ Bundles part (nums t.bundle) (nums t.signed) t.owed t.most parts

inductive Reply
  | nothing
  | receipt (e : Entry) (waits : Bool)
  | shows (p : Post) (parts : List Bytes)
inductive Delivery
  | waits
  | lapsed
  | due (held : List (ℕ × Bytes × Bytes))

/-- The closed rounds from the oldest one that the member has not passed. -/
def due {A : Type} (closed : List (ℕ × A)) (round : ℕ) : List (ℕ × A) := closed.dropWhile (·.1 < round)

namespace Shelf
variable {P : Type} [LinearOrder P] (s : Shelf P)

def bytes (n : Name) : Option Bytes := (look s.pieces n).map (·.bytes)
def Holds (n : Name) : Prop := (look s.pieces n).isSome

/-- These readers may draw the stream too, and all draw it anew in a later round. -/
def grant (n : Name) (S : Parties) (round : ℕ) : Shelf P :=
  let old := (look s.readers n).getD (∅, round)
  { s with readers := put s.readers n (old.1 ∪ S, max old.2 round)
           streams := if old.2 < round then s.streams.renew n else s.streams }

/-- Blocks stay, tables and keys from an epoch on, and other pieces from a round on. Readers and marks go with their
pieces. -/
def forget (round : Option ℕ) (epoch : ℕ) : Shelf P :=
  let pieces := s.pieces.filter fun x =>
    if 3 ≤ x.1.kind then x.1.kind = 5 ∨ epoch ≤ x.2.since else ∃ r ∈ round, r ≤ x.2.since
  { s with pieces, readers := s.readers.filter fun x => (look pieces x.1.piece).isSome
           streams := s.streams.forget fun n => (look pieces n).isSome }

/-- The session has ended and this epoch begins: its pieces go, and tests that have begun no longer count. -/
def close (epoch : ℕ) : Shelf P := { s.forget none epoch with bundles := [], turn := s.turn + 1 }

def change (n : Name) (f : Piece → Piece) : Shelf P :=
  { s with pieces := ((look s.pieces n).map fun x => ChainStreams.Spec.put s.pieces n (f x)).getD s.pieces }
/-- A held piece is kept from this round or epoch on. -/
def renew (n : Name) (since : ℕ) : Shelf P := s.change n fun x => { x with since := max x.since since }
/-- The first bytes under a name stay. -/
def put (n : Name) (b : Bytes) (since : ℕ) : Shelf P :=
  if s.Holds n then s.renew n since else { s with pieces := ChainStreams.Spec.put s.pieces n ⟨b, since, none⟩ }
def fragment (n : Name) (b : Bytes) : Shelf P := s.change n fun x => { x with fragment := some b }

/-- The node votes for a block, and serves the last 64. -/
def vote (voters : List P) (height : ℕ) (d b : Bytes) : Shelf P :=
  let pieces := ChainStreams.Spec.put s.pieces (toLex (5, d)) ⟨b, height, none⟩
  match (if s.Holds (toLex (5, d)) then s.voted else s.voted ++ [(d, voters)]) with
  | old :: later =>
    if 64 ≤ later.length then
      { s with pieces := erase pieces (toLex (5, old.1)), voted := later, streams := s.streams.renew (toLex (13, old.1)) }
    else { s with pieces, voted := old :: later }
  | [] => { s with pieces }

def Uncoded (n : Name) : Prop := ∃ x ∈ look s.pieces n, x.fragment = none
/-- The bytes of a stream: the piece, or the own fragment once it is made. -/
def ready (n : Name) : Option Bytes := (look s.pieces n.piece).bind fun x => if n.IsShard then x.fragment else some x.bytes

/-- The round or epoch from which a piece is kept, and the committee among which it is coded. -/
def committee (c : Chain P) (n : Name) : Option (ℕ × List P) :=
  if n.kind < 3 then c.session.map fun x => (x.2.round + 1, c.names)
  else if n.kind = 5 then some (0, ((s.voted.find? (·.1 = n.digest)).map (·.2)).getD c.voters)
  else (c.named.find? fun x => ∃ d ∈ (if n.kind = 3 then x.2.roots.table else x.2.roots.keys), List.ofFn d = n.digest).map
    fun x => (x.1, x.2.names)
def Knows (c : Chain P) (n : Name) : Prop := s.Holds n ∨ n.kind ≠ 5 ∧ (s.committee c n).isSome

/-- Tables, keys and blocks go in fragments to all peers, and pieces of a session to their readers. -/
def Allowed (c : Chain P) (p : P) (n : Name) : Prop :=
  if 3 ≤ n.piece.kind then n.IsShard else ∃ j ∈ place c.names p, ∃ x ∈ look s.readers n, j ∈ x.1

variable (st : setup.Setup) (void : Dig)

/-- The head of a post, if the node holds bytes that fit it. -/
def head (p : Post) : Option Bytes := (s.bytes (named 0 p.digest)).filter fun b => Fits st p (nums b)

/-- The part of a post for reader j, or the piece that is missing and may still come. void is the digest of the empty
part, which all hold. -/
def part (p : Post) (j : ℕ) : Except (Option Name) Bytes :=
  match s.head st p with
  | none => .error (if s.Holds (named 0 p.digest) then none else some (named 0 p.digest))
  | some signed =>
    match (partOf (nums signed) j).filter (· ≠ void) with
    | none => .ok []
    | some d =>
      match s.bytes (named 1 d) with
      | none => .error (some (named 1 d))
      | some b => if b.length ≤ maxPart st p.step then .ok b else .error none
def HasPart (p : Post) (j : ℕ) : Prop := ∃ b, s.part st void p j = .ok b
def Lacks (p : Post) (j : ℕ) : Prop := ∃ n, s.part st void p j = .error (some n)

/-- A post that counts, with the own part, is kept from its round on. -/
def count (me round : ℕ) (x : ℕ × Place) : Shelf P :=
  let s' := s.renew (named 0 x.2.post.digest) round
  (((s.head st x.2.post).bind fun b => partOf (nums b) me).map fun d => s'.renew (named 1 d) round).getD s'
/-- A head that stands goes in fragments to the participants whose receipts do not name it. -/
def grantHead (participants : Parties) (round : ℕ) (x : ℕ × Place) : Shelf P :=
  s.grant (named 8 x.2.post.digest) (participants \ x.2.heads) round
/-- An owed part of a post that counts goes in fragments to its reader. -/
def grantCounted (participants : Parties) (round : ℕ) (x : ℕ × Place) : Shelf P :=
  let parts := ((s.head st x.2.post).map fun b =>
    (members x.2.owed).filterMap fun j => (partOf (nums b) j).map (j, ·)).getD []
  parts.foldl (fun s y => s.grant (named 9 y.2) {y.1} round) (s.grantHead participants round x)

/-- A final block with the session c. Pieces are served until the round after the next has closed, and kept while the
member works on their round. -/
def finalized (c : Session) (height me : ℕ) (working : Option ℕ) : Shelf P :=
  let counted := (c.closed.map placed).getD []
  let s := counted.foldl (fun s => s.count st me (c.round - 1)) s
  let s := if c.since = height ∧ c.stage = .posts then
    { s.forget (some (min (c.round - 2) (working.getD c.round))) 0 with bundles := [], turn := s.turn + 1 } else s
  let s := if 2 ≤ rank c.stage then (placed c.posts).foldl (fun s => s.grantHead c.participants c.round) s else s
  counted.foldl (fun s => s.grantCounted st c.participants (c.round - 1)) s

/-- The test that a shown bundle needs, if none has begun and the node holds the head and the bundle. -/
def test (round : ℕ) (x : ℕ × Place) : Option Test :=
  x.2.shown.bind fun y => if (look s.bundles (shown round x.1 y.2)).isSome then none else
    (s.head st x.2.post).bind fun signed => (s.bytes (named 2 y.2)).map fun bundle =>
      ⟨shown round x.1 y.2, s.turn, bundle, signed, x.2.owed, maxPart st x.2.post.step, y.1⟩
/-- What the test of a shown bundle has given. -/
def tested (round : ℕ) (x : ℕ × Place) : Option Bool := x.2.shown.bind fun y => (look s.bundles (shown round x.1 y.2)).join

/-- A result counts only if its test has begun since the bundles were last cleared. -/
def unbundled (key : Shown) (turn : ℕ) (parts : Option (List (Bytes × Bytes))) : Shelf P × Bool :=
  if turn = s.turn ∧ (look s.bundles key).isSome then
    ((parts.getD []).foldl (fun s x => s.put (toLex (1, x.1)) x.2 (ofLex key).1)
      { s with bundles := ChainStreams.Spec.put s.bundles key (some parts.isSome) }, true)
  else (s, false)

/-- The receipt or the show of the running stage, with the tests that begin. A receipt names all that is held, and says
whether more may come. -/
def reply (c : Session) (me : ℕ) : Shelf P × Reply × List Test :=
  if ¬ c.Listed me ∨ c.Done then (s, .nothing, []) else
  match c.stage with
  | .posts => (s, .nothing, [])
  | .heads => (s, .receipt (.heads c.round me (c.those fun a => (s.head st a.post).isSome)
      (c.those (fun a => s.HasPart st void a.post me) ∩ c.bound) [])
      (∃ x ∈ placed c.posts, s.Lacks st void x.2.post me), [])
  | .shows =>
    match (c.posts me).filter (·.owed ≠ ∅) with
    | none => (s, .nothing, [])
    | some a => (s, (((members a.owed).mapM fun j => (s.part st void a.post j).toOption).map (.shows a.post)).getD .nothing, [])
  | .bundles =>
    let tests := (placed c.posts).filterMap (s.test st c.round)
    ({ s with bundles := tests.foldl (fun m t => ChainStreams.Spec.put m t.key none) s.bundles },
      .receipt (.bundles c.round me (((placed c.posts).filter (s.tested c.round · = some true)).map (·.1)).toFinset [])
        (∃ x ∈ placed c.posts, x.2.shown.isSome ∧ s.tested c.round x = none), tests)

/-- The posts that counted age rounds ago, once all heads and all owed parts are held. -/
def deliver (counted : ℕ → Option Place) (reader age : ℕ) : Delivery :=
  let one (x : ℕ × Place) := (s.head st x.2.post).bind fun signed =>
    match s.part st void x.2.post reader with
    | .ok b => some (x.1, signed, b)
    | .error _ => if reader ∈ x.2.owed then none else some (x.1, signed, [])
  match (placed counted).mapM one with
  | some held => .due held
  | none => if 2 < age then .lapsed else .waits

/-- Pieces and fragments fit a stream, and the list of voted blocks has 64 entries at most. -/
structure Good (B : ℕ) : Prop where
  maps : Rises s.pieces ∧ Rises s.readers ∧ Rises s.bundles
  short : ∀ x ∈ s.pieces, x.2.bytes.length < 2 ^ 32 ∧ ∀ b ∈ x.2.fragment, b.length < 2 ^ 32
  voted : s.voted.length ≤ 64 ∧ ∀ x ∈ s.voted, x.2.length ≤ 128
  streams : s.streams.Good B
end Shelf
end Refine.ChainDesk.Spec
