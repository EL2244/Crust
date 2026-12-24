import Refine.ChainDesk.Spec.Shelf
/-! # Requests of peers, fragments in line, entries, and the streams that a node needs -/
noncomputable section
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig Fits maxPart Begins rank)
open Refine.Seed.Log (frame)

variable {P : Type} [LinearOrder P]

/-! ## Requests -/

/-- The fragment of a piece for party k of n is to be made, for a peer. -/
structure Code (P : Type) where
  peer : P
  piece : Name
  (n k : ℕ)
  bytes : Bytes
  turn : ℕ

/-- The node's name, the requests that wait with the ticks at which they came, the piece that is being coded for each
peer and window, and the number of sessions that have ended. -/
structure Room (P : Type) where
  me : P
  parked : List (P × List (Name × Asked × ℕ)) := []
  coding : List ((P ×ₗ ℕ) × Name) := []
  turn : ℕ := 0

/-- Room and shelf, with the messages and jobs so far. -/
structure Desk (P : Type) where
  room : Room P
  shelf : Shelf P
  sends : List (P × Message) := []
  jobs : List (Code P) := []

namespace Room
variable (r : Room P)
def waiting (p : P) (n : Name) : Option (Asked × ℕ) := (look r.parked p).bind (look · n)
def leave (p : P) (n : Name) : Room P :=
  { r with parked := ((look r.parked p).map fun m => put r.parked p (erase m n)).getD r.parked }
def Codes (piece : Name) : Prop := ∃ x ∈ r.coding, x.2 = piece
/-- A peer's room holds 260 requests, and one that waits can be renewed in a full room. -/
def park (p : P) (n : Name) (a : Asked) (since : ℕ) (fresh : Prop) : Room P :=
  let m := (look r.parked p).getD []
  { r with parked := put r.parked p (if (m.length < 260 ∨ (look m n).isSome) ∧ fresh then put m n (a, since) else m) }
/-- The session has ended. -/
def close : Room P :=
  { r with parked := r.parked.map fun x => (x.1, x.2.filter (3 ≤ ·.1.piece.kind))
           coding := r.coding.filter (3 ≤ ·.2.kind), turn := r.turn + 1 }
/-- Each peer has 260 waiting requests at most, and no piece is coded twice at a time. -/
structure Good : Prop where
  maps : Rises r.parked ∧ Rises r.coding
  rooms : ∀ x ∈ r.parked, Rises x.2 ∧ x.2.length ≤ 260
  once : (r.coding.map (·.2)).Nodup
end Room

namespace Desk
variable (d : Desk P) (c : Chain P)

/-- One piece at a time for each peer and window, and only by a member of the piece's committee. -/
def code (p : P) (piece : Name) (b : Bytes) : Desk P :=
  match (d.shelf.committee c piece).bind fun x => (place x.2 d.room.me).map (x.2.length, ·) with
  | some (n, k) =>
    if look d.room.coding (toLex (p, piece.lane)) = none ∧ ¬ d.room.Codes piece then
      { d with room.coding := put d.room.coding (toLex (p, piece.lane)) piece
               jobs := d.jobs ++ [⟨p, piece, n, k, b, d.room.turn⟩] }
    else d
  | none => d

/-- A request that drew nothing waits if it comes from a party, or is for a table, keys or block that the node knows. It
lapses after 256 ticks unless the piece is held and its fragment is not yet made, whether or not the node can make it. -/
def wait (p : P) (n : Name) (a : Asked) (since now : ℕ) (codes : Prop) : Desk P :=
  if (if n.piece.kind < 3 then p ∈ c.names else d.shelf.Allowed c p n ∧ d.shelf.Knows c n.piece) then
    { d with room := d.room.park p n a since (codes ∨ now < since + 256) }
  else d

/-- A request of p for the stream n, which came at the tick since. A request for a block that is not held is ended at
once, a withdrawal is confirmed, and only a peer that is allowed draws chunks. -/
def want (p : P) (n : Name) (new : Asked) (since now : ℕ) : Desk P :=
  if 5 < n.piece.kind then d
  else if n.piece.kind = 5 ∧ 0 < new.count ∧ ¬ d.shelf.Holds n.piece then
    { d with sends := d.sends ++ [(p, .chunk n (2 ^ 32 - 1) new.place [])] }
  else if new.count = 0 then { d with room := d.room.leave p n, sends := d.sends ++ [(p, .chunk n 0 0 [])] }
  else
    let waiting := (d.room.waiting p n).map (·.1)
    let a := d.shelf.streams.due p n waiting new
    if ¬ d.shelf.Allowed c p n then d.wait c p n (join waiting a) since now False else
    match d.shelf.ready n, d.shelf.bytes n.piece with
    | some b, _ =>
      let served := d.shelf.streams.serve p n b a
      let d' := { d with shelf.streams := served.1, sends := d.sends ++ served.2.map (p, ·) }
      if served.2 = [] then d'.wait c p n (join waiting a) since now False
      else if waits waiting a true = none then { d' with room := d.room.leave p n } else d'
    | none, some b => (d.code c p n.piece b).wait c p n (join waiting a) since now True
    | none, none => d.wait c p n (join waiting a) since now False

/-- A waiting request is looked at again. -/
def again (p : P) (n : Name) (now : ℕ) : Desk P :=
  match d.room.waiting p n with
  | some (a, since) => { d with room := d.room.leave p n }.want c p n a since now
  | none => d

/-- The first fragment in the window of done for which p waits, and whose piece is held, not coded and not at work. -/
def next (p : P) (done : Name) : Option Name :=
  (((look d.room.parked p).getD []).map (·.1)).find? fun n => n.IsShard ∧ n.piece.lane = done.lane ∧ n.piece ≠ done ∧
    ¬ d.room.Codes n.piece ∧ d.shelf.Uncoded n.piece ∧ d.shelf.Allowed c p n

/-- The fragment of a piece is made. The peer that asked first and all who wait for it go on, each with one more piece. -/
def coded (p : P) (piece : Name) (b : Bytes) (now : ℕ) : Desk P :=
  let waiters := (d.room.parked.filter fun x => x.1 = p ∨ (look x.2 piece.shard).isSome).map (·.1)
  waiters.foldl (fun d q => (d.next c q piece).elim id (fun n d => d.again c q n now) (d.again c q piece.shard now))
    { d with room.coding := erase d.room.coding (toLex (p, piece.lane)), shelf := d.shelf.fragment piece b }

/-- A fragment for the committee of a session that has ended is dropped. -/
def made (p : P) (piece : Name) (b : Bytes) (turn now : ℕ) : Desk P :=
  if piece.kind < 3 ∧ turn ≠ d.room.turn then d else d.coded c p piece b now

/-- All waiting requests are looked at again. -/
def retry (now : ℕ) : Desk P :=
  (d.room.parked.flatMap fun x => x.2.map (x.1, ·)).foldl (fun d y => d.want c y.1 y.2.1 y.2.2.1 y.2.2.2 now)
    { d with room.parked := [] }
end Desk

/-! ## Fragments in line -/

/-- A fragment from party k of n, with the shards of its piece. -/
structure Shard (P S : Type) where
  peer : P
  piece : Name
  shards : S
  (slot n k : ℕ)
  bytes : Bytes

/-- The number of a slot for each piece that is sought, with its shards unless they are at work, the last number given,
and the fragments that wait. -/
structure Slots (P S : Type) where
  shards : List (Name × ℕ × Option S) := []
  made : ℕ := 0
  arrived : List (P × Name × Bytes) := []

namespace Slots
variable {S : Type} (s : Slots P S)
/-- Shards that come back count only in the slot from which they came. -/
def back (n : Name) (slot : ℕ) (x : S) : Slots P S :=
  if ∃ y ∈ look s.shards n, y.1 = slot then { s with shards := put s.shards n (slot, some x) } else s
/-- The session has ended, so its fragments leave the line. -/
def close : Slots P S := { s with arrived := s.arrived.filter (3 ≤ ·.2.1.kind) }
/-- A slot stands for just the pieces of which fragments are wanted. -/
def seek (fresh : S) (wanted : Wanted P) : Slots P S :=
  let coded := (wanted.map fun x => (ofLex x.1).2).filter (·.IsShard) |>.map (·.piece)
  let kept := s.shards.filter (·.1 ∈ coded)
  { s with made := s.made + 1
           shards := coded.foldl (fun m n => if (look m n).isSome then m else put m n (s.made + 1, some fresh)) kept }
/-- A fragment goes to work under its sender's place in the committee, waits, or is dropped. -/
def hand (sh : Shelf P) (c : Chain P) (r : Slots P S × List (Shard P S)) (x : P × Name × Bytes) :
    Slots P S × List (Shard P S) :=
  match (sh.committee c x.2.1).bind fun y => (place y.2 x.1).map (y.2.length, ·), look r.1.shards x.2.1 with
  | some (n, k), some (slot, some v) =>
    ({ r.1 with shards := put r.1.shards x.2.1 (slot, none) }, r.2 ++ [⟨x.1, x.2.1, v, slot, n, k, x.2.2⟩])
  | some _, some (_, none) => ({ r.1 with arrived := r.1.arrived ++ [x] }, r.2)
  | _, _ => r
def decode (sh : Shelf P) (c : Chain P) : Slots P S × List (Shard P S) :=
  s.arrived.foldl (hand sh c) ({ s with arrived := [] }, [])
end Slots

/-! ## Entries and signatures on roots -/

/-- Steps 10 and 27 sign roots. -/
def Vouches (step : ℕ) : Prop := step = 10 ∨ step = 27
/-- Read as a delivery to j with an empty part, the head gives one post of this step under the listed keys. -/
def Listed (H : Refine.Seed.Log.Calls) (st : setup.Setup) (step j : ℕ) (signed : Bytes) : Prop :=
  1 ≤ j ∧ j ≤ st.n.val ∧ ∃ l ∈ Refine.Seed.Log.posts H st.n.val st.keys (Refine.Seed.dig st.sid) step j
    (j % 256 :: (nums signed ++ frame [])), l.length = 1
/-- The head has the body y. -/
def Body (signed : Bytes) (y : List ℕ) : Prop := ∃ step count rest, Begins (nums signed) (step :: count :: y) rest

/-- Signatures on roots by step and party, and the interval in which a peer last spent a test of kind 0 (a signature),
1 (an entry) or 2 (a root). -/
structure Gate (P : Type) where
  vouches : List ((ℕ ×ₗ ℕ) × Bytes) := []
  tried : List ((P ×ₗ ℕ) × ℕ) := []
inductive Verdict | refused | pooled | tested

namespace Gate
variable (g : Gate P)
def Spent (p : P) (kind now : ℕ) : Prop := look g.tried (toLex (p, kind)) = some now
def spend (p : P) (kind now : ℕ) : Gate P := { g with tried := put g.tried (toLex (p, kind)) now }
def own (step j : ℕ) (signed : Bytes) : Gate P := { g with vouches := put g.vouches (toLex (step, j)) signed }

/-- The first valid signature of each kind is kept, from its signer. After a false one no other is tested. -/
def vouch (H : Refine.Seed.Log.Calls) (c : Chain P) (p : P) (signed : Bytes) (now : ℕ) : Gate P × Bool :=
  match c.session, place c.names p with
  | some (st, _), some j =>
    let step := (nums signed).getD 4 0
    if Vouches step ∧ look g.vouches (toLex (step, j)) = none ∧ ¬ g.Spent p 0 now ∧
        Fits st ⟨step, signed.length, 0⟩ (nums signed) then
      if Listed H st step j signed then (g.own step j signed, true) else (g.spend p 0 now, false)
    else (g, false)
  | _, _ => (g, false)

/-- An entry is tested if it comes from its signer, or from any party if it is a root, and its place is open on the
board and in the pool. -/
def Admits (c : Chain P) (pool : List Entry) (p : P) (e : Entry) (now : ℕ) : Prop :=
  ∃ x ∈ c.session, (x.2.Ahead e ∨ x.2.Admits e) ∧ (∀ o ∈ pool, o.place ≠ e.place) ∧
    match e.place with
    | some y => 1 ≤ y.2.2 ∧ c.names[y.2.2 - 1]? = some p ∧ ¬ g.Spent p 1 now
    | none => p ∈ c.names ∧ ¬ g.Spent p 2 now
/-- A root spends the peer's test of roots. A false entry spends its test of entries, as section 5 of specs/simplex-prepared.md asks. -/
def judge (s : Session) (p : P) (e : Entry) (now : ℕ) : Gate P × Verdict :=
  if e.place = none then (g.spend p 2 now, .tested)
  else if s.rules.Authentic e then (g, .pooled) else (g.spend p 1 now, .refused)

/-- The signatures of this step with the body of the own one, once they are t or more. -/
def quorum (step : ℕ) (own : Option Bytes) (t : ℕ) : Option (List (ℕ × Bytes × Bytes)) :=
  let same := g.vouches.filter fun x => (ofLex x.1).1 = step ∧ ∀ y, Body x.2 y ↔ ∃ o ∈ own, Body o y
  if same.length < t then none else some (same.map fun x => ((ofLex x.1).2, x.2, []))
end Gate

/-! ## Needs -/

/-- A place for which streams are opened: the list of peers, the set among them, the name of the stream, the order and the bound. -/
structure Need (P : Type) where
  names : List P
  holders : Parties
  piece : Name
  (order most : ℕ)

/-- The streams of a need go to each peer in the set but the node itself. -/
def Need.streams (me : P) (x : Need P) : List ((P ×ₗ Name) × ℕ × ℕ) :=
  ((members x.holders).filterMap (x.names[· - 1]?)).filter (· ≠ me) |>.map fun p => (toLex (p, x.piece), x.order, x.most)
/-- A stream that is opened for several places takes the lowest order and the largest bound. -/
def add (w : Wanted P) (x : (P ×ₗ Name) × ℕ × ℕ) : Wanted P :=
  let old := (look w x.1).getD x.2
  put w x.1 (min old.1 x.2.1, max old.2 x.2.2)
def gather (me : P) (w : Wanted P) (needs : List (Need P)) : Wanted P := (needs.flatMap (·.streams me)).foldl add w

section
variable (fragment : ℕ → ℕ → ℕ) (s : Shelf P)

/-- A named table, or its keys once the table is in use, from all members that they serve. -/
def rootNeeds (c : Chain P) (ready : ℕ → Prop) (read : Dig → Prop) : List (Need P) :=
  c.named.filterMap fun (epoch, x) =>
    let (kind, root, most) := if ready epoch then (4, x.roots.keys, x.st.plan.count.val * 2647)
      else (3, x.roots.table, x.roots.size + 4 + 6753 * x.st.n.val)
    (root.filter fun d => ¬ s.Holds (named kind d) ∧ ¬ read d).map fun d =>
      ⟨x.names, Finset.Icc 1 128, named (kind + 8) d, epoch, fragment x.st.n.val most⟩

/-- A lacked block from each announcer, the newest view first. -/
def blockNeeds (c : Chain P) (h : Heard P) : List (Need P) :=
  (h.seen.filter (·.2.lacks = some true)).flatMap fun x => x.2.voters.map fun y =>
    ⟨c.voters, {y.1}, toLex (13, x.1.digest), 2 ^ 64 - 1 - x.1.view, fragment c.voters.length y.2⟩

variable (names : List P) (st : setup.Setup) (void : Dig) (me : ℕ)

/-- What is missing of a post, whole from its maker j and in fragments from these holders. -/
def postNeeds (round j : ℕ) (p : Post) (heads parts : Parties) : List (Need P) :=
  match s.part st void p me with
  | .error (some n) =>
    let (most, holders) := if n.kind = 0 then (p.size, heads) else (maxPart st p.step, parts)
    [⟨names, {j}, n, round, most⟩, ⟨names, holders, n.shard, round, fragment st.n.val most⟩]
  | _ => []
def bundleNeeds (round j size : ℕ) (d : Dig) : List (Need P) :=
  if s.Holds (named 2 d) then [] else [⟨names, {j}, named 2 d, round, size⟩]

/-- A participant needs the counted posts of rounds that it has not passed, the posts on the board and in the pool, and
the bundles that are shown or whose show the board admits. -/
def sessionNeeds (c : Session) (working : Option ℕ) (closed : List (ℕ × (ℕ → Option Place))) (pool : List Entry) :
    List (Need P) :=
  if ¬ c.Listed me then [] else
    ((closed.filter fun x => ∃ w ∈ working, w ≤ x.1).flatMap fun x => (placed x.2).flatMap fun y =>
      postNeeds fragment s names st void me x.1 y.1 y.2.post y.2.heads (if me ∈ y.2.owed then y.2.bundles else ∅)) ++
    ((placed c.posts).flatMap fun y =>
      postNeeds fragment s names st void me c.round y.1 y.2.post (if 2 ≤ rank c.stage then y.2.heads else ∅) ∅) ++
    (pool.flatMap fun | .post r j p _ => postNeeds fragment s names st void me r j p ∅ ∅ | _ => []) ++
    ((placed c.posts).flatMap fun y => y.2.shown.toList.flatMap fun z => bundleNeeds s names c.round y.1 z.1 z.2) ++
    pool.flatMap fun e => match e with
      | .shows _ j size d _ => if c.Admits e then bundleNeeds s names c.round j size d else []
      | _ => []
end
end Refine.ChainDesk.Spec
