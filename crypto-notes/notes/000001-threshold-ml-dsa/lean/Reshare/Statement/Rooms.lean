import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Two rooms and a pointer: whole writes that leave nothing behind

A host keeps one record in one of two fixed rooms, and a pointer of two cells names the room that serves. A write fills
the free room, sets the first cell and then the second, clears the other room, and only then does its act go on. A start
takes the string of a cell that reads, writes it again first to this cell and then to the other, clears each room that it
does not name, and only then serves. An erasure is a write of a version that lacks the secret.

The adversary picks each version and the next move. A crash may cut each write, and a write that fails is a cut. A room
whose fill or clearing was cut may hold bytes of all that it held and of all that was written, and does not read whole. A
cell whose write was cut may read as each string that was written to it since the last write that ended, or never read
again. A cut leaves each bit old or new, so a cut write of the one string that a cell holds leaves it whole. So a cell
with one such string is sure to read, and no other is. A read that fails for a time stops its act, so that act is not scheduled.

A write that ends is durable and covers its room, no write is in flight at a start, and checks tell a whole room from a
cut one. Loads that fail for good, drops, names, bars, several records, changes of stored bytes, memory, backups, restored
disks, other writers, slots with keys and the cipher are not in the model.
-/

namespace Reshare.Rooms

/-- Parts of the rule that a control may take out. -/
structure Rule where
  /-- a write goes to the room that the pointer does not name -/
  beside : Bool
  /-- the act goes on only after the other room is clear -/
  waits : Bool
  /-- a start writes the pointer again -/
  again : Bool
  /-- it writes first to the cell that it has read -/
  ownFirst : Bool
  /-- a start at which no cell reads stops, and does not write *none* -/
  stops : Bool

/-- The whole rule. -/
def full : Rule := ⟨true, true, true, true, true⟩

/-- A string of the pointer: a room, or none. -/
abbrev Str := Option Bool

/-- Where the host is, in memory. -/
inductive Phase
  /-- it serves through this string, and what rests on the record may leave -/
  | idle (p : Str)
  /-- the string is to be written to this cell, which may be the last -/
  | setting (p : Str) (cell last : Bool)
  /-- the other room is still to be cleared -/
  | pointed (p : Str)
  /-- after a crash or a failure -/
  | down
  deriving DecidableEq

/-- The state of the host, for versions `V` and secrets `S`. -/
structure State (V S : Type) where
  /-- the secrets of which bytes may lie in each room -/
  left : Bool → Finset S
  /-- the version that each room holds whole -/
  whole : Bool → Option V
  /-- the strings that each cell may give -/
  may : Bool → Finset Str
  phase : Phase
  /-- a note: the version that served when the host was last idle -/
  served : Option V
  /-- a note: the version of the write that began since then -/
  tried : Option V

/-- The moves that the adversary may schedule. -/
inductive Act (V : Type)
  | fill (v : V) | cutFill (v : V) | set | cutSet | clear | cutClear | crash
  /-- a start that reads this string from this cell -/
  | start (cell : Bool) (p : Str)
  /-- a start at which no cell reads, also where whole cells fail to load for a time -/
  | blind

variable {V S : Type} [DecidableEq S]

/-- The room that a write takes. -/
def free (u : Rule) : Str → Bool
  | none => false
  | some r => if u.beside then !r else r

/-- The host serves again, through the string `p`. -/
def State.rest (st : State V S) (p : Str) : State V S :=
  { st with phase := .idle p, served := p.bind st.whole, tried := none }

/-- One move, or none if its test fails. `holds v` are the secrets in version `v`. -/
def step (holds : V → Finset S) (u : Rule) (st : State V S) (a : Act V) : Option (State V S) :=
  match a, st.phase with
  | .fill v, .idle p =>
    some { st with left := Function.update st.left (free u p) (holds v), whole := Function.update st.whole (free u p) (some v)
                   phase := .setting (some (free u p)) false false, tried := some v }
  | .cutFill v, .idle p =>
    some { st with left := Function.update st.left (free u p) (st.left (free u p) ∪ holds v)
                   whole := Function.update st.whole (free u p) none, phase := .down, tried := some v }
  | .set, .setting p c false => some { st with may := Function.update st.may c {p}, phase := .setting p (!c) true }
  | .set, .setting p c true =>
    let st' := { st with may := Function.update st.may c {p}, phase := .pointed p }
    some (if u.waits then st' else st'.rest p)
  | .cutSet, .setting p c _ => some { st with may := Function.update st.may c (insert p (st.may c)), phase := .down }
  | .clear, .pointed p =>
    some (State.rest { st with left := fun r => if p = some r then st.left r else ∅
                               whole := fun r => if p = some r then st.whole r else none } p)
  | .cutClear, .pointed p => some { st with whole := fun r => if p = some r then st.whole r else none, phase := .down }
  | .crash, _ => some { st with phase := .down }
  | .start c p, .down => if p ∈ st.may c then
      some { st with phase := if u.again then .setting p (if u.ownFirst then c else !c) false else .pointed p } else none
  | .blind, .down => if u.stops then none else some { st with phase := .setting none false false }
  | _, _ => none

/-- A sequence of moves. -/
def run (holds : V → Finset S) (u : Rule) : State V S → List (Act V) → Option (State V S)
  | st, [] => some st
  | st, a :: as => (step holds u st a).bind fun st' => run holds u st' as

/-- An empty disk. -/
def start : State V S := ⟨fun _ => ∅, fun _ => none, fun _ => {none}, .idle none, none, none⟩

/-- After any moves under the whole rule. **Nothing is left:** while the host serves, each secret of which a byte lies in
a room is one of the version that serves. **Whole or not at all:** each move that lets the host serve again gives the
version that served before or the one whose write began since, so nothing is lost and no older version returns.
**It ends:** at a host that is down one cell is sure to read, and the host serves again by its own steps. -/
def Claim : Prop :=
  ∀ (V S : Type) [DecidableEq S] (holds : V → Finset S) (moves : List (Act V)) (st : State V S),
    run holds full start moves = some st →
      (∀ p, st.phase = .idle p → p.bind st.whole = st.served ∧ ∀ r, ∀ x ∈ st.left r, ∃ v, st.served = some v ∧ x ∈ holds v) ∧
      (∀ a st' p, step holds full st a = some st' → st'.phase = .idle p →
        st'.served = st.served ∨ (st.tried.isSome ∧ st'.served = st.tried)) ∧
      (st.phase = .down → ∃ c p, st.may c = {p} ∧
        ∃ st', run holds full st [.start c p, .set, .set, .clear] = some st' ∧ st'.phase = .idle p)

end Reshare.Rooms
