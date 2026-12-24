import Refine.ChainStreams.Spec
import Refine.ChainBoard.Spec.Posts
/-! # What the chain has told a node, and the blocks that voters announce

This folder writes the rules of section 5 of specs/simplex-prepared.md that a node applies to its peers, as functions
with no input or output. Maps, names and streams are those of Refine.ChainStreams.Spec, and sessions, places and entries
those of Refine.ChainBoard.Spec. -/
noncomputable section
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Roots)
open _root_.Consensus.Receipts (faults)

/-- An epoch whose table or keys the chain has named. -/
structure Coming (P : Type) where
  st : setup.Setup
  roots : Roots
  names : List P

/-- The final height, the session with its set-up, its parties, the voters on the next height, and the named epochs. -/
structure Chain (P : Type) where
  height : ℕ
  session : Option (setup.Setup × Session)
  (names voters : List P)
  named : List (ℕ × Coming P)

/-- The number of a peer in a list, from 1. -/
def place {P : Type} (names : List P) (p : P) : Option ℕ := (names.findIdx? (· = p)).map (· + 1)

/-- The view, height and digest of a block. -/
abbrev Told := ℕ ×ₗ ℕ ×ₗ Bytes
def Told.view (x : Told) : ℕ := (ofLex x).1
def Told.height (x : Told) : ℕ := (ofLex (ofLex x).2).1
def Told.digest (x : Told) : Bytes := (ofLex (ofLex x).2).2

/-- The announcers of a block with the lengths that they name, whether the node lacks it, and whether it has asked its
store. -/
structure Seen where
  voters : List (ℕ × ℕ) := []
  lacks : Option Bool := none
  asked : Bool := false

/-- The announced blocks, each voter's last view, announcements for the next epoch, the heights of an epoch and the
most bytes of a block. -/
structure Heard (P : Type) where
  seen : List (Told × Seen)
  told : List (ℕ × ℕ)
  early : List (P × List (Told × ℕ))
  (length largest : ℕ)

namespace Heard
variable {P : Type} [LinearOrder P] (h : Heard P)

/-- The blocks that voter k has announced, the oldest first. -/
def own (k : ℕ) : List (Told × Seen) := h.seen.filter fun x => (look x.2.voters k).isSome

/-- With 64 announcements, the oldest one of voter k gives way. -/
def makeRoom (k : ℕ) : List (Told × Seen) :=
  match h.own k with
  | (x, s) :: _ =>
    if (h.own k).length < 64 then h.seen
    else if erase s.voters k = [] then erase h.seen x else put h.seen x { s with voters := erase s.voters k }
  | [] => h.seen

/-- An announcement. A party of the session may announce for the next epoch, 64 blocks at most, which wait. Otherwise
it counts from a voter, among four or more, above the final height, in the running epoch, within the bound, and in a
view above the voter's last. The reply says whether a lacked block has a new holder, and whether to ask the store. -/
def «have» (c : Chain P) (p : P) (x : Told) (size : ℕ) : Heard P × Bool × Bool :=
  let running := (c.height + 1) / h.length
  if x.height / h.length = running + 1 ∧ p ∈ c.names then
    let waiting := (look h.early p).getD []
    ({ h with early := put h.early p (if waiting.length < 64 then waiting ++ [(x, size)] else waiting) }, false, false)
  else match place c.voters p with
    | none => (h, false, false)
    | some k =>
      if c.height < x.height ∧ 4 ≤ c.voters.length ∧ x.height / h.length = running ∧ size ≤ h.largest ∧
          ∀ last ∈ look h.told k, last < x.view then
        let s := (look (h.makeRoom k) x).getD {}
        let voters := put s.voters k size
        let ask : Bool := faults c.voters.length < voters.length ∧ s.asked = false
        ({ h with told := put h.told k x.view, seen := put (h.makeRoom k) x { s with voters, asked := s.asked || ask } },
          s.lacks = some true, ask)
      else (h, false, false)

/-- A change of the record of an announced block. -/
def change (x : Told) (f : Seen → Seen) : Heard P :=
  { h with seen := ((look h.seen x).map fun s => put h.seen x (f s)).getD h.seen }
/-- The node votes for the block. -/
def voted (x : Told) : Heard P := h.change x fun s => { s with lacks := some false, asked := true }
/-- A drawn block counts only under the view, height and digest of an announcement. -/
def taken (x : Told) : Heard P × Bool := (h.change x fun s => { s with lacks := some false }, (look h.seen x).isSome)
/-- The store's answer counts only if this record asked and nothing else is known. -/
def held (x : Told) (holds : Bool) : Heard P × Bool :=
  if ∃ s ∈ look h.seen x, s.asked ∧ s.lacks = none then (h.change x fun s => { s with lacks := some (!holds) }, !holds)
  else (h, false)
def finalized (height : ℕ) : Heard P := { h with seen := h.seen.filter (height < ·.1.height) }

/-- An epoch begins: views start again, and the announcements that waited count, by peer and in their order. -/
def begin (c : Chain P) : Heard P × Bool × List Told :=
  (h.early.flatMap fun e => e.2.map (e.1, ·)).foldl
    (fun r y => let z := r.1.have c y.1 y.2.1 y.2.2; (z.1, r.2.1 || z.2.1, if z.2.2 then r.2.2 ++ [y.2.1] else r.2.2))
    ({ h with told := [], early := [] }, false, [])

/-- Among n voters, each announced block has announcers, a voter has at most 64 announcements and at most one for a
view, none above its last view, and a peer has at most 64 that wait. -/
structure Good (n : ℕ) : Prop where
  length : 0 < h.length
  maps : Rises h.seen ∧ Rises h.told ∧ Rises h.early
  voters : ∀ x ∈ h.seen, Rises x.2.voters ∧ x.2.voters ≠ [] ∧
    ∀ y ∈ x.2.voters, 1 ≤ y.1 ∧ y.1 ≤ n ∧ y.2 ≤ h.largest ∧ ∃ last ∈ look h.told y.1, x.1.view ≤ last
  few : ∀ k, (h.own k).length ≤ 64 ∧ (h.own k).Pairwise (·.1.view < ·.1.view)
  early : ∀ e ∈ h.early, e.2.length ≤ 64
  four : h.seen ≠ [] → 4 ≤ n
end Heard
end Refine.ChainDesk.Spec
