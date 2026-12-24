import Refine.ChainLocked.Spec.Forms
/-! # Records, locked blocks, what a node keeps of them, and the client

S gives the hash of headers and the test of vote keys, O the hashes of the sessions, and L the heights of an epoch. -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open _root_.Consensus (Suite Committee Header Proposal Digest ascii faults quorum epochOf IsLast digest)
open Refine.Chain (Listed SignedBy)
open Refine.Freshet.Spec
open Refine.RangeKeys.Spec (cut)

def note (d : Digest) (e : ℕ) : Bytes := d.1 ++ be 8 e
/-- What the key of a session signs behind the salt. -/
def message (d : Digest) (p : Proposal) : Bytes := be 8 p.view ++ [56] ++ note d p.epoch ++ be 8 p.parent ++ p.payload
variable (S : Suite) (O : Oracles) (L : ℕ)
/-- The vote keys of a term in the frame of its votes, if no two are equal. -/
def members (s : Setting) (K : Committee) (d : Digest) : Option Members :=
  (newMembers O s (ascii "simplex-lists" ++ d.1) (K.flatMap (·.key))).toOption
/-- The bytes l are a list of valid signatures on the body by exactly count members. -/
def Signs (K : Committee) (d : Digest) (body : Bytes) (count : ℕ) (l : Bytes) : Prop :=
  ∃ c, Listed K.length count l c ∧ ∀ x ∈ c, SignedBy S K d body x.1 x.2
/-- The length of a card without its list and with it, if the card serves epoch e of this term from view 1 on and count
members, more than f, vouch for it. -/
def vouched (K : Committee) (d : Digest) (e count : ℕ) (card : Bytes) : Option (ℕ × ℕ) := do
  let s : Setting := ⟨K.length⟩
  let (τ, a) ← (readTerms s card 64).toOption
  let m ← members O s K d
  if s.Ok ∧ τ.note = note d e ∧ τ.first = 1 ∧ s.f < count ∧ a + s.listLen count ≤ card.length ∧
    Signs S K d (vouchBody m (card.take 64) τ) count (cut card a (s.listLen count)) then some (a, a + s.listLen count) else none
/-- The digest of the table at the head of a card, and the epoch in its note. -/
def tabOf (card : Bytes) : Option Bytes := if card.length < 64 then none else some (card.take 64)
def served (card : Bytes) : Option ℕ := if card.length < 121 then none else some (numberAt card 113 8)

/-- The card of the running session, whether it is retired, and the card for the next epoch. No card is the empty string. -/
structure Board where (running : Bytes) (retired : Bool) (next : Bytes)
def Board.empty : Board := ⟨[], false, []⟩
/-- The head of the bytes is a list of f + 1 calls to retire the session of this card. -/
def Retires (K : Committee) (d : Digest) (card x : Bytes) : Prop :=
  let count := faults K.length + 1
  let size := Setting.listLen ⟨K.length⟩ count
  64 ≤ card.length ∧ size ≤ x.length ∧ Signs S K d (14 :: card.take 64) count (x.take size)
/-- The board after a block of epoch e that is not the last: nothing, one card with T vouches, or one retirement. -/
def Board.apply (b : Board) (K : Committee) (d : Digest) (e : ℕ) : Bytes → Option Board
  | [] => none
  | kind :: x =>
    if kind = 0 then some b
    else if kind = 1 ∧ b.next = [] then (vouched S O K d (e + 1) (quorum K.length) x).map fun r => { b with next := x.take r.1 }
    else if kind = 2 ∧ b.running ≠ [] ∧ b.retired = false ∧ Retires S K d b.running x then some { b with retired := true }
    else none
/-- The board after a block, and whether the block is locked. A last block records nothing, and a turn drops the card. -/
def Board.after (b : Board) (K : Committee) (h : Header) (payload : Bytes) : Option (Board × Bool) :=
  if ¬ IsLast L h.height then
    (b.apply S O K h.domain (epochOf L h.height) payload).map fun c => (c, decide (c.running ≠ [] ∧ c.retired = false))
  else if payload.head? ≠ some 0 then none
  else some (if h.IsTurn then .empty else ⟨b.next, false, []⟩, false)

/-! ## What a node knows of the records -/

/-- The store is of the epoch of the next height, and at most one block ahead. -/
def Fits (height stored : ℕ) : Prop := epochOf L (height + 1) * L ≤ stored + 1 ∧ stored ≤ height + 1
/-- The stored height, and the board after the block of this height. -/
def found (height : ℕ) : Option (ℕ × Board × Board) → ℕ × Board
  | some (a, before, after) => (a, if height < a then before else after)
  | none => (height, .empty)
structure After where (height : ℕ) (board : Board) (locked : Bool)
/-- The tested blocks by digest, the committee for proposals, the cards by epoch, the height of the newest board on disk with the board after the final block at which the node stands,
and the epoch for which the node has called to retire. -/
structure Records where
  (blocks : Bytes → Option After) (committee : Option Committee) (cards : ℕ → Option Bytes) (stored : ℕ × Board) (asked : Option ℕ)
/-- A table newly recorded, a session newly retired, a turn, and the boards that go to the store. -/
structure Settled where (recorded : Option Bytes) (retired turn : Bool) (write : Option (Board × Board))
namespace Records
def withCard (cards : ℕ → Option Bytes) (card : Bytes) : ℕ → Option Bytes :=
  fun e => if served card = some e then some card else cards e
def new (stored : Option (ℕ × Board × Board)) : Records :=
  ⟨fun _ => none, none, (stored.toList.flatMap fun x => [x.2.1.running, x.2.1.next, x.2.2.running, x.2.2.next]).foldl withCard
    fun _ => none, (0, .empty), none⟩
variable (r : Records)
def note (x : Bytes) (a : After) : Records := { r with blocks := Function.update r.blocks x (some a) }
/-- A block that the node has not tested is not locked. -/
def Locked (payload : Bytes) : Prop := ∃ a ∈ r.blocks payload, a.locked = true
/-- The node calls once in an epoch, and not for a retired session. -/
def stalled (e : ℕ) : Bool × Records :=
  if r.stored.2.retired then (false, r) else (decide (r.asked ≠ some e), { r with asked := some e })
/-- The record for a block on a tested parent: a retirement that the desk offers and the board takes, else such a card, else
nothing. An empty offer goes untested. -/
def build (parent : Header) (retirements cards : ℕ → Option Bytes) : Option Bytes := do
  let b := (← r.blocks (digest S parent).1).board
  let height := parent.height.val + 1
  let e := epochOf L height
  let d := if parent.IsTurn then digest S parent else parent.domain
  let offer (kind : Fin 256) (x : Option Bytes) : Option Bytes := (x.map (kind :: ·)).filter fun record => record.length = 1 ∨
    ¬ IsLast L height ∧ ∃ K ∈ r.committee, (b.apply S O K d e record).isSome
  ((offer 2 (retirements e)).or (offer 1 (cards (e + 1)))).or (some [0])
/-- The block with header h, digest x and board b is final. Blocks below it and cards older than two epochs are dropped. The
store takes a new height if the board has changed or the block is a last one. -/
def finalized (h : Header) (x : Bytes) (K : Committee) (b : Board) : Settled × Records :=
  let e := epochOf L (h.height + 1)
  let kept := h.height ≤ r.stored.1 ∨ r.stored.2 = b ∧ ¬ IsLast L h.height
  (⟨if r.stored.2.next = [] then tabOf b.next else none, b.retired && !r.stored.2.retired, decide h.IsTurn,
      if kept then none else some (r.stored.2, b)⟩,
    { r with blocks := fun y => (r.blocks y).filter fun a => h.height < a.height ∨ y = x
             committee := some K
             cards := fun k => if k = e then (if b.running = [] then none else some b.running) else if k + 2 < e then none else r.cards k
             stored := (if kept then r.stored.1 else h.height, b) })
/-- The node goes on from a block in epoch e with the board that it found. Cards of this and of later epochs come from that
board alone, and the block is not locked. -/
def resume (x : Bytes) (height e : ℕ) (found : ℕ × Board) (K : Committee) : Records :=
  { r.note x ⟨height, found.2, false⟩ with
    committee := some K
    cards := fun k => if k < e then r.cards k else if k = e ∧ found.2.running ≠ [] then some found.2.running else none
    stored := found }
end Records
/-- The keys of a recorded card, if it names this term and epoch. -/
def recorded (n : ℕ) (d : Digest) (e : ℕ) (card : Bytes) : Option Carded :=
  ((readCard ⟨n⟩ card).toOption.map (·.1)).filter fun k => (⟨n⟩ : Setting).Ok ∧ k.terms.note = note d e
/-- The epoch below which a node erases when it enters epoch e. With no live vote key it is 2^64 - 1, and a name of that epoch
goes only by the erasure above e + 1, a bound that untranslated code gives. -/
def below (e : ℕ) (signs served : Bool) : ℕ := if signs then e + if served then 0 else 1 else 2 ^ 64 - 1

/-! ## The client -/

/-- The keys of an epoch, from a card with f + 1 vouches and nothing behind them. -/
def keys (K : Committee) (d : Digest) (e : ℕ) (card : Bytes) : Option Carded := do
  let r ← vouched S O K d e (faults K.length + 1) card
  let k ← (readCard ⟨K.length⟩ card).toOption
  if r.2 = card.length then some k.1 else none
/-- The header is of this term and epoch, neither a last block nor a turn, and the finalization passes FIPS 204's Verify, at the bounds on the loops of the crate mldsa, under
the key of its view. -/
def IsFinal (d : Digest) (e : _root_.Consensus.U64) (k : Carded) (h : Header) (view parent : _root_.Consensus.U64) (fin : Bytes) : Prop :=
  2 ≤ L ∧ ¬ IsLast L h.height ∧ ¬ h.IsTurn ∧ h.domain = d ∧ epochOf L h.height = e ∧
    k.Takes Stock (message d ⟨e, view, parent, (digest S h).1⟩) fin

end Refine.ChainLocked.Spec
