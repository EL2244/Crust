import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint

/-!
# Entries that name space: an erasure finds what a cut write left

One host keeps secret *objects* (a share, a deal, a seed) in the blocks of a disk. Before it writes a secret byte of an
object it writes an *entry* that names all space that the object will take. An object is erased on a durable *cause*
(a word, a key file, a closing mark): its space is cleared, its entry is removed, and only then does the host *tell* that
it has erased. Later objects may take the same blocks.

The adversary picks the next move freely. A write that a crash cuts is the same move as a whole one, since both leave
secret bytes in the block. A clearing may be cut after any block. A removal may read as done and come back after a crash,
until it is flushed. A read that fails stops its act, so that act is not scheduled.

Entries and causes are written whole or not at all and are durable at once, a block that is cleared holds nothing, and a
block is overwritten in place. A name serves once, and a cause stays. Loads that fail (but for the control on `stands`),
writes in flight, acts that read an object beside its cause, memory, backups, restored disks and other writers are not in
the model.
-/

namespace Reshare.Space

/-- Parts of the rule that a control may take out. -/
structure Rule where
  /-- secret bytes go only into the space that the entry names -/
  inside : Bool
  /-- an entry that fails to load still bars its space -/
  stands : Bool
  /-- space is free only once the removal of its entry is durable -/
  flushed : Bool
  /-- the entry goes only after all its space is cleared -/
  last : Bool
  /-- no write follows the cause -/
  closed : Bool

/-- The whole rule. -/
def full : Rule := ⟨true, true, true, true, true⟩

/-- The state of an entry. -/
inductive Entry
  | unborn | standing
  /-- the removal reads as done and is not yet durable -/
  | going
  | gone
  deriving DecidableEq

/-- The state of the host. -/
structure State (O B : Type) where
  entry : O → Entry
  /-- on disk: the cause of the erasure -/
  cause : O → Bool
  /-- the object whose secret bytes, whole or cut, lie in the block -/
  block : B → Option O
  /-- in memory: the clearing has run to its end -/
  clean : O → Bool
  /-- the word that the object is erased has left -/
  told : O → Bool
  /-- a note: the object has written into the block -/
  wrote : O → B → Bool

/-- The moves that the adversary may schedule. -/
inductive Act (O B : Type)
  | reserve (o : O)
  | write (o : O) (b : B)
  | cause (o : O)
  /-- one block of a clearing that is then cut -/
  | clearOne (o : O) (b : B)
  | clearAll (o : O)
  | remove (o : O)
  | flush (o : O)
  /-- a crash brings back an entry whose removal was not durable -/
  | revive (o : O)
  | crash
  | tell (o : O)

variable {O B : Type} [Fintype O] [DecidableEq O] [DecidableEq B]

/-- The entry bars its space from other objects. -/
def bars (u : Rule) : Entry → Bool
  | .standing => u.stands
  | .going => u.flushed
  | _ => false

/-- One move, or none if its test fails. `space o` is what the entry of `o` names. -/
def step (space : O → Finset B) (u : Rule) (st : State O B) : Act O B → Option (State O B)
  | .reserve o =>
    if st.entry o = .unborn ∧ ∀ o', bars u (st.entry o') = true → Disjoint (space o) (space o') then
      some { st with entry := Function.update st.entry o .standing } else none
  | .write o b =>
    if st.entry o = .standing ∧ (u.closed = true → st.cause o = false) ∧
        (if u.inside then b ∈ space o else st.block b = none) then
      some { st with block := Function.update st.block b (some o)
                     wrote := fun o' b' => decide (o' = o ∧ b' = b) || st.wrote o' b' } else none
  | .cause o => if st.entry o = .standing then some { st with cause := Function.update st.cause o true } else none
  | .clearOne o b =>
    if st.entry o = .standing ∧ st.cause o = true ∧ b ∈ space o then
      some { st with block := Function.update st.block b none, clean := fun _ => false } else none
  | .clearAll o =>
    if st.entry o = .standing ∧ st.cause o = true then
      some { st with block := fun b => if b ∈ space o then none else st.block b
                     clean := Function.update st.clean o true } else none
  | .remove o =>
    if st.entry o = .standing ∧ st.cause o = true ∧ (u.last = true → st.clean o = true) then
      some { st with entry := Function.update st.entry o .going } else none
  | .flush o => if st.entry o = .going then some { st with entry := Function.update st.entry o .gone } else none
  | .revive o =>
    if st.entry o = .going then some { st with entry := Function.update st.entry o .standing, clean := fun _ => false }
    else none
  | .crash => some { st with clean := fun _ => false }
  | .tell o => if st.entry o = .gone then some { st with told := Function.update st.told o true } else none

/-- A sequence of moves. -/
def run (space : O → Finset B) (u : Rule) : State O B → List (Act O B) → Option (State O B)
  | st, [] => some st
  | st, a :: as => (step space u st a).bind fun st' => run space u st' as

/-- An empty disk. -/
def start : State O B := ⟨fun _ => .unborn, fun _ => false, fun _ => none, fun _ => false, fun _ => false, fun _ _ => false⟩

/-- After any moves under the whole rule: **nothing is left** of an object whose erasure was told; **no block is cleared or
taken** from an object with no cause, which does not say that the block holds a whole write; and an object with a standing entry and a cause **can be erased** by the host's own steps. -/
def Claim : Prop :=
  ∀ (O B : Type) [Fintype O] [DecidableEq O] [DecidableEq B] (space : O → Finset B) (moves : List (Act O B))
    (st : State O B), run space full start moves = some st → ∀ o,
      (st.told o = true → ∀ b, st.block b ≠ some o) ∧
      (st.cause o = false → ∀ b, st.wrote o b = true → st.block b = some o) ∧
      (st.entry o = .standing → st.cause o = true →
        ∃ st', run space full st [.clearAll o, .remove o, .flush o, .tell o] = some st' ∧ st'.told o = true)

end Reshare.Space
