import Mathlib

/-!
# What a node keeps of the board on disk (steps 1 and 2 of OnFinal in specs/simplex-prepared.md)

Node is a model by hand of the service's calls finalized and resume and of the actor's step on a final block. Only the
calls of the journal and pick are tied to code. The encoding of the board after the final block of height h is enc h. A
process takes the blocks in order. It writes before it joins a session, and the chain's stores take a block after both
and before the next block comes, which holds if the store of blocks hands on one block at a time. A process may stop at
any point, and the next one starts from the disk and from the tip of the chain's stores. A stop within a start changes
nothing or leaves its one write.

A node last began at the height start, at genesis or at the turn to which it walked, and knows the board of that height
until it has passed a turn itself. The record may outlive the chain's stores, and the node then begins again at any
height of the same chain. Writes are whole and last, and one process runs at a time. These are no cases here: the loss
of both, which is the one way on for a node that has lost the record, the loss of the record while the tip is the
height start, and an older copy of the record or of the stores. After each a node can join a session again, and an older
copy can give it a false board.
-/

namespace Refine.ChainBoard.Spec

structure Journal where
  height : ℕ
  board : List ℕ
  seen : ℕ

/-- The boards before and after the block if they go to disk, and the journal after it. -/
def Journal.finalized (j : Journal) (h : ℕ) (b : List ℕ) : Option (List ℕ × List ℕ) × Journal :=
  if h ≤ j.height then (none, { j with board := b })
  else if b = j.board then (none, j)
  else (some (j.board, b), { j with height := h, board := b })

/-- The height that goes to disk with the boards. -/
def Journal.mark (j : Journal) : ℕ := max j.height j.seen

inductive Pick | before | after | first | lost
  deriving DecidableEq

/-- At the height start no record is needed. Above it a record must fit. -/
def pick (height : Option ℕ) (tip start : ℕ) : Pick :=
  if tip ≤ start then .first else
    match height with
    | some h => if tip + 1 < h ∨ h < start then .lost else if tip < h then .before else .after
    | none => .lost

/-- The record on disk. -/
structure Saved where
  height : ℕ
  seen : ℕ
  before : List ℕ
  after : List ℕ

/-- The tip of the chain's stores, the record on disk, the journal in memory, and the heights at which any process
joined a session. -/
structure Node where
  tip : ℕ
  disk : Option Saved
  journal : Journal
  joined : List ℕ

variable (enc : ℕ → List ℕ) (Opens : ℕ → Prop) [DecidablePred Opens]

/-- A process starts, or refuses to. It passes the known height to pick, and writes the known board if it takes it. -/
def Node.restart (n : Node) (known : ℕ × List ℕ) : Option Node :=
  let seen := (n.disk.map (·.seen)).getD 0
  match pick (n.disk.map (·.height)) n.tip known.1, n.disk with
  | .before, some x => some { n with journal := ⟨x.height, x.before, seen⟩ }
  | .after, some x => some { n with journal := ⟨x.height, x.after, seen⟩ }
  | .first, _ =>
    let j : Journal := ⟨n.tip, known.2, seen⟩
    some { n with journal := j, disk := some ⟨n.tip, j.mark, known.2, known.2⟩ }
  | _, _ => none

/-- What a process knows at its start: the height start with its board, or, once it has passed a turn, the height 0
with any board. -/
def Knows (start tip : ℕ) (known : ℕ × List ℕ) : Prop := known = (start, enc start) ∨ known.1 = 0 ∧ start < tip

/-- The first steps on the next block: the journal and its write, then the join, if the block opens a session above
the height seen. -/
def Node.written (n : Node) : Node :=
  let x := n.journal.finalized (n.tip + 1) (enc (n.tip + 1))
  { n with journal := x.2, disk := (x.1.map fun y => ⟨n.tip + 1, x.2.mark, y.1, y.2⟩).or n.disk }
def Node.joins (n : Node) : Node :=
  if Opens (n.tip + 1) ∧ n.journal.seen < n.tip + 1 then { n with joined := (n.tip + 1) :: n.joined } else n

/-- The states in which a process can stop: between blocks, after the write and after the join. -/
def Stops (n m : Node) : Prop := m = n ∨ m = n.written enc ∨ m = (n.written enc).joins Opens

/-- The states between blocks that a node reaches from an empty disk, with the height at which it last began. -/
inductive Reached : ℕ → Node → Prop
  | first {s r} : Node.restart ⟨s, none, ⟨0, [], 0⟩, []⟩ (s, enc s) = some r → Reached s r
  | final {s n} : Reached s n → Reached s { (n.written enc).joins Opens with tip := n.tip + 1 }
  | stops {s n m k r} : Reached s n → Stops enc Opens n m → Knows enc s n.tip k → m.restart k = some r → Reached s r
  | outlives {s n m t r} : Reached s n → Stops enc Opens n m → Node.restart { m with tip := t } (t, enc t) = some r →
      Reached t r

/-- Let each block that opens a session change the board. After any stops and losses of the chain's stores the journal
holds the board of the tip, and no session is joined twice. After a further stop the node starts again, and above the
height start it does not if the record is lost. -/
def Kept : Prop := ∀ (enc : ℕ → List ℕ) (Opens : ℕ → Prop) [DecidablePred Opens],
  (∀ h, Opens (h + 1) → enc (h + 1) ≠ enc h) → ∀ start n, Reached enc Opens start n →
    n.journal.board = enc n.tip ∧ n.joined.Nodup ∧ ∀ m k, Stops enc Opens n m → Knows enc start n.tip k →
      (m.restart k).isSome ∧ (start < n.tip → Node.restart { m with disk := none } k = none)

end Refine.ChainBoard.Spec
