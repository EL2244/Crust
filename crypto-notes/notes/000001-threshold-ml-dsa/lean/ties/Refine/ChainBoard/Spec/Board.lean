import Consensus.Receipts.Statement

/-!
# The board of a session, as section 4 of specs/simplex-prepared.md gives it

Parties are the numbers 1 to n. What depends on the committee, the plan and the keys stands in Rules. The round is a
counter of 16 bits, which stops at 65,535.
-/

noncomputable section
namespace Refine.ChainBoard.Spec

open Finset Classical
open Consensus.Receipts (Stage)

abbrev Bytes := List ℕ
abbrev Dig := Fin 48 → Fin 256
abbrev Parties := Finset ℕ

/-- A post: its step, and the size and digest of its head. -/
structure Post where
  (step size : ℕ)
  digest : Dig

/-- A post on the board, with the readers that hold its head, those to whom a part is owed, the size and digest of the
bundle of these parts, and the readers that hold the bundle. -/
structure Place where
  post : Post
  heads : Parties := ∅
  owed : Parties := ∅
  shown : Option (ℕ × Dig) := none
  bundles : Parties := ∅

inductive Entry
  | post (round sender : ℕ) (p : Post) (sig : Bytes)
  | heads (round reader : ℕ) (heads parts : Parties) (sig : Bytes)
  | shows (round sender size : ℕ) (digest : Dig) (sig : Bytes)
  | bundles (round reader : ℕ) (bundles : Parties) (sig : Bytes)
  | root (root : Dig) (cover proof : Bytes)

/-- The round, the stage and the signer. A root has none. -/
def Entry.place : Entry → Option (ℕ × Stage × ℕ)
  | .post r j .. => some (r, .posts, j)
  | .heads r j .. => some (r, .heads, j)
  | .shows r j .. => some (r, .shows, j)
  | .bundles r j .. => some (r, .bundles, j)
  | .root .. => none

/-- The bytes of a string of this length behind its length, which takes one byte for each seven bits. -/
def counted (len : ℕ) : ℕ := Nat.log 128 len + 1 + len

/-- The bytes of an entry in a block. -/
def Entry.size : Entry → ℕ
  | .post _ _ _ s => 58 + counted s.length
  | .heads _ _ _ _ s => 37 + counted s.length
  | .shows _ _ _ _ s => 57 + counted s.length
  | .bundles _ _ _ s => 21 + counted s.length
  | .root _ c p => 49 + counted c.length + counted p.length

structure Roots where
  table : Option Dig := none
  size : ℕ := 0
  keys : Option Dig := none

/-- The head of a block's payload. -/
structure Record where
  (view parent : ℕ)
  seeds : List (Fin 32 → Fin 256)
  next : Roots
  entries : List Entry

/-- The parent's view, and the last 16 at most of the views that were skipped since. -/
def Record.views (r : Record) : List ℕ :=
  r.parent :: List.range' (max (r.parent + 1) (r.view - 16)) (r.view - max (r.parent + 1) (r.view - 16))

/-- The committee's sizes, the number of keyed views, the bounds on parts and heads by step, and the tests of
signatures: on an entry, on the root of a table, and on the root of keys beside that of the table. The size of a table
comes from its root and cover. -/
structure Rules where
  (n f t keys : ℕ)
  (maxPart maxHead : ℕ → ℕ)
  Authentic : Entry → Prop
  tableSize : Dig → Bytes → Option ℕ
  TableSigned : Dig → Bytes → Prop
  KeysSigned : Dig → Dig → Bytes → Prop

/-- The dealing (step 2), and for keys the dealing (18) and the slices of squares (20). -/
def BoundStep (step : ℕ) : Prop := step = 2 ∨ step = 18 ∨ step = 20

structure Session where
  rules : Rules
  round : ℕ
  stage : Stage
  since : ℕ
  participants : Parties
  steps : ℕ → ℕ
  posts : ℕ → Option Place
  readers : Parties
  named : ℕ
  roots : Roots
  closed : Option (ℕ → Option Place)

/-- The session that opens at height h. -/
def Session.start (R : Rules) (h : ℕ) : Session :=
  ⟨R, 1, .posts, h, Icc 1 R.n, fun _ => 0, fun _ => none, ∅, 0, {}, none⟩

/-- The number after a round. -/
def succ (round : ℕ) : ℕ := min (round + 1) 65535
/-- The order of the stages. -/
def rank : Stage → ℕ | .posts => 0 | .heads => 1 | .shows => 2 | .bundles => 3
/-- The posts of the parties in S. -/
def among (posts : ℕ → Option Place) (S : Parties) : ℕ → Option Place := fun j => if j ∈ S then posts j else none

namespace Session
variable (s : Session)

/-- Nothing is left to make, and the board takes no further entry. -/
def Done : Prop := s.roots.keys.isSome ∨ (s.roots.table.isSome ∧ s.rules.keys = 0)
def Listed (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ s.rules.n ∧ j ∈ s.participants
def Held (readers : Parties) : Prop := s.rules.t ≤ #readers
/-- The senders whose posts pass the test p. -/
def those (p : Place → Prop) : Parties := (Icc 1 s.rules.n).filter fun j => ∃ a ∈ s.posts j, p a
def senders : Parties := s.those fun _ => True
def parted : Parties := s.those fun a => 0 < s.rules.maxPart a.post.step
def owing : Parties := s.those fun a => a.owed ≠ ∅
def shown : Parties := s.those fun a => a.shown.isSome
/-- The senders of bound posts, if there are more than f. -/
def bound : Parties :=
  if s.rules.f < #(s.those fun a => BoundStep a.post.step) then s.those fun a => BoundStep a.post.step else ∅

/-- Steps 1 to 3 belong to rounds 1 to 3. After them a sender's steps rise, and lie from the round to two above it.
For keys, steps rise within a batch, and a join (17) starts the next. Steps 10 and 27 sign roots and are no posts. -/
def Follows (round j step : ℕ) : Prop :=
  if s.roots.table.isSome then step = 17 ∨ (s.steps j < step ∧ 17 < step ∧ step < 27)
  else if round ≤ 3 then step = round
  else s.steps j < step ∧ step < 10 ∧ round ≤ step ∧ step ≤ round + 2

/-- The place that the entry would fill is open. The root of the keys differs from that of the table. -/
def Admits (e : Entry) : Prop :=
  (∀ x ∈ e.place, x.1 = s.round ∧ x.2.1 = s.stage ∧ s.Listed x.2.2) ∧ ¬ s.Done ∧
  match e with
  | .post r j p _ => s.posts j = none ∧ s.Follows r j p.step ∧ p.size ≤ s.rules.maxHead p.step
  | .heads _ j H P _ => j ∉ s.readers ∧ H ⊆ s.senders ∧ P ⊆ H ∩ s.bound
  | .shows _ j size _ _ =>
    ∃ a ∈ s.posts j, a.owed ≠ ∅ ∧ a.shown = none ∧ size ≤ #a.owed * (4 + s.rules.maxPart a.post.step)
  | .bundles _ j B _ => j ∉ s.readers ∧ B ⊆ s.shown
  | .root r _ _ => s.roots.table ≠ some r

/-- The entry belongs to a later stage of the round or to the next round. A post for the next round fits once posts has
ended or holds its sender's post, or if it is a join for keys after round 7. -/
def Ahead (e : Entry) : Prop :=
  ∃ x ∈ e.place, (x.1 = s.round + 1 ∨ x.1 = s.round ∧ rank s.stage < rank x.2.1) ∧ s.Listed x.2.2 ∧ ¬ s.Done ∧
  match e with
  | .post r j p _ => (p.step = 17 ∧ 0 < s.rules.keys ∧ 7 < r ∨
      (s.stage ≠ .posts ∨ (s.posts j).isSome) ∧ s.Follows r j p.step) ∧ p.size ≤ s.rules.maxHead p.step
  | _ => True

/-- The next round opens at height h. -/
def next (h : ℕ) : Session :=
  { s with round := succ s.round, stage := .posts, since := h, readers := ∅, posts := fun _ => none }

/-- First the root of the table, with the low 32 bits of the size that its cover gives, then the root of the keys, with
no cover. -/
def name (root : Dig) (cover proof : Bytes) : Option Session :=
  match s.roots.table with
  | none => (s.rules.tableSize root cover).bind fun size =>
      if s.rules.TableSigned root proof then
        some { s with roots := { s.roots with table := some root, size := size % 2 ^ 32 }, named := succ s.round }
      else none
  | some table =>
      if cover = [] ∧ s.rules.KeysSigned table root proof then some { s with roots := { s.roots with keys := some root } }
      else none

def put (h : ℕ) : Entry → Option Session
  | .post _ j p _ => some { s with posts := Function.update s.posts j (some { post := p })
                                   steps := Function.update s.steps j p.step }
  | .heads _ j H P _ => some { s with
      readers := insert j s.readers
      posts := fun i => (s.posts i).map fun a => { a with
        heads := if i ∈ H then insert j a.heads else a.heads
        owed := if i ∈ s.bound \ P then insert j a.owed else a.owed } }
  | .shows _ j size d _ =>
      some { s with posts := Function.update s.posts j ((s.posts j).map fun a => { a with shown := some (size, d) }) }
  | .bundles _ j B _ => some { s with
      readers := insert j s.readers
      posts := fun i => (s.posts i).map fun a => { a with bundles := if i ∈ B then insert j a.bundles else a.bundles } }
  | .root r c p => (s.name r c p).map (·.next h)

/-- Apply: the session after the entry, or none for a refusal. -/
def apply (h : ℕ) (e : Entry) : Option Session := if s.Admits e ∧ s.rules.Authentic e then s.put h e else none

/-- The stage ends, where late says that its deadline has come. -/
def Ends (late : Prop) : Prop :=
  match s.stage with
  | .posts => s.Held s.senders ∧ (late ∨ s.senders = s.participants)
  | .heads => late ∨ s.senders ⊆ s.readers ∨ (#s.parted ≤ s.rules.f ∧ s.those (fun a => ¬ s.Held a.heads) = ∅)
  | .shows => late ∨ s.those (fun a => a.owed ≠ ∅ ∧ a.shown = none) = ∅
  | .bundles => late ∨ s.senders ⊆ s.readers ∨ s.those (fun a => a.shown.isSome ∧ ¬ s.Held a.bundles) = ∅

def enter (stage : Stage) (h : ℕ) : Session := { s with stage := stage, since := h, readers := ∅ }

/-- The posts count that owe nothing or whose bundle is held. After round 1 their senders are the participants. -/
def close (h : ℕ) : Session :=
  let count := s.those fun a => a.owed = ∅ ∨ s.Held a.bundles
  next { s with closed := some (among s.posts count), participants := if s.round = 1 then count else s.participants } h

/-- The posts that stand: the head is held, and at most f parts are owed. -/
def standing : Session := { s with posts := among s.posts (s.those fun a => s.Held a.heads ∧ #a.owed ≤ s.rules.f) }

/-- Advance, at the end of the block of height h, with w heights until a deadline. -/
def advance (w h : ℕ) : Session :=
  if s.Ends (s.since + w ≤ h) then
    match s.stage with
    | .posts => s.enter .heads h
    | .heads => if s.standing.owing = ∅ then s.standing.close h else s.standing.enter .shows h
    | .shows => if s.shown = ∅ then s.close h else s.enter .bundles h
    | .bundles => s.close h
  else s

/-- The session after a block with these entries, if all of them count. -/
def block (w h : ℕ) (entries : List Entry) : Option Session :=
  (entries.foldlM (fun s e => apply s h e) { s with closed := none }).map (·.advance w h)

/-- A leader takes an entry if it counts, 1,024 at most, within the room or as the first. The state holds the session,
the entries taken and their bytes. -/
def take (h room : ℕ) (x : Session × List Entry × ℕ) (e : Entry) : Session × List Entry × ℕ :=
  if x.2.1.length < 1024 ∧ (x.2.2 = 0 ∨ x.2.2 + e.size ≤ room) then
    ((x.1.apply h e).map fun s => (s, x.2.1 ++ [e], x.2.2 + e.size)).getD x
  else x

/-- The entries of a leader's block: roots first. -/
def fill (h : ℕ) (pool : List Entry) (room : ℕ) : List Entry :=
  ((pool.filter (·.place.isNone) ++ pool.filter (·.place.isSome)).foldl (take h room) (s, [], 0)).2.1

end Session

/-- The board after a block: the roots for the epoch of the next height, and the session for the epoch after it. -/
structure Board where
  running : Roots
  session : Option Session

/-- What the last block of an epoch must name. -/
def Board.next (b : Board) : Roots := (b.session.map (·.roots)).getD {}

/-- The board after a block with this record, if it is valid. The last block of an epoch has no entry, names the roots
and drops the session. Another block names none, and may open a session after its entries. -/
def Board.step (b : Board) (w h : ℕ) (last : Bool) (opens : Option Rules) (r : Record) : Option Board :=
  if last then (if r.entries = [] ∧ r.next = b.next then some ⟨r.next, none⟩ else none)
  else if r.next = {} then
    (match b.session with
      | some s => (s.block w h r.entries).map some
      | none => if r.entries = [] then some none else none).map fun s =>
      ⟨b.running, (opens.map (Session.start · h)).or s⟩
  else none

end Refine.ChainBoard.Spec
