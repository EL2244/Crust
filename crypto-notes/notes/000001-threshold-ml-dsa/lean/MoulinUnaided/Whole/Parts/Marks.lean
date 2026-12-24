import MoulinUnaided.Layout.Join
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Leak
/-! # Splitting the flat game by the first honest party

This module defines the flat game. It runs below the digests with one World, one book of the lattice commitment, one
state after the final check, and no test of places. A key belongs to place `x` if the first honest party of its first
committee stands at place `x`. The layer `apart` sends each run on the keys of place `x` to the game of that place. It
plays all other runs on its own copy of the flat game, with the oracles of the game below. After each start that is
accepted, it starts an idle run on the other side, so that runs keep their numbers on both sides. Final checks,
signing requests, keys and stored shares have their own numbers on each side, and `apart` computes them from its
marks. It enforces the caps of the flat game itself. The claims state two things under the premises of the setup.
First, the chance to win the strict flat game is at most the sum over all places `x` of the chance that `apart`, run
with the same adversary, wins the game of place `x`. Second, `apart` makes few calls. -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task)
open _root_.Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}

/-- `Whole no` holds when `no` is the number that the layer of digests gives to the stored share that `no` encodes. -/
def Whole (no : ℕ) : Prop := invFun recOf (recOf no) = no

/-- A final check that passed. It records its side, its task, and the number of its key both in the flat game and on its
side. -/
structure Passed (G : Box.Setup) where (side : Bool) (task : Moulin.Engine.Task (eng G)) (key own : ℕ)
/-- The record that `apart` keeps. It holds the side, the party and the task of each run, and the final checks that
passed. It also holds the side and the final check of each signing request, the side of each written stored share
(newest first), the log after the final check, and the count of attempts. -/
structure Marks (G : Box.Setup) where
  (runs : List (Bool × Box.Party G × Moulin.Engine.Task (eng G))) (gates : List (Passed G)) (waves : List (Bool × ℕ)) (recs : List Bool) (tags : List (Box.Tag G)) (met : ℕ)
/-- The number on its own side of entry `i` of the list of sides `l`. This number counts the earlier entries of `l` that
have the same side. -/
def rank (l : List Bool) (i : ℕ) : ℕ := (l.take i).count (l.getD i false)
variable (m : Marks G)
/-- The side of each final check that passed, in order. -/
def Marks.sides : List Bool := m.gates.map (·.side)
/-- The number of a stored share on its side. The run of the share becomes the rank of that run on its side. If the key
number of the share equals the key of its final check in the flat game, it becomes the number of that key on the side.
Any other key number is moved above that number, so it stays different from it. -/
def Marks.number (no : ℕ) : ℕ := let y := recOf no
  invFun recOf { y with run := rank m.sides y.run, of := m.gates[y.run]?.elim 0 fun g => if y.of = g.key then g.own else g.own + 1 + y.of }
/-- Party `j` is the first honest party among the old parties of task `t`, and `t.to` is set. -/
def isFirstHonest (j : Box.Party G) (t : Moulin.Engine.Task (eng G)) : Prop := (honest t.old).head? = some j ∧ t.to.isSome
/-- The tests of the strict game on stored shares, read on the marks. A key generation always passes them. A batch or a resharing passes
only if the number of its stored share satisfies `Whole` and the run of that share is the run of a final check that
has passed. -/
def Marks.Holds (t : Moulin.Engine.Task (eng G)) : Prop := match t.kind with
  | .make _ => True
  | .batch _ _ no _ | .hand _ _ no _ => Whole no ∧ (recOf no).run < m.gates.length
/-- The cap on final checks of the kind of task `t` has been reached. The cap is `G.R` for key generation, `G.B` for
batches, and `G.Rh` for resharing. -/
def Marks.Full (t : Moulin.Engine.Task (eng G)) : Prop := match t.kind with
  | .make _ => G.R ≤ m.gates.countP (·.task.kind matches .make _)
  | .batch .. => G.B ≤ m.gates.countP (·.task.kind matches .batch ..)
  | .hand .. => G.Rh ≤ m.gates.countP (·.task.kind matches .hand ..)
/-- The marks after a run on task `t` passes the final check on side `s`. A key generation takes the next key number in
the flat game and the next key number on side `s`. A batch or a resharing takes the key numbers of the final check
that produced its stored share. -/
def Marks.pass (s : Bool) (t : Moulin.Engine.Task (eng G)) : Marks G :=
  let made (p : Passed G → Bool) := m.gates.countP fun g => p g && g.task.kind matches .make _
  let key : ℕ × ℕ := match t.kind with
    | .make _ => (made fun _ => true, made (·.side = s))
    | .batch _ _ no _ | .hand _ _ no _ => m.gates[(recOf no).run]?.elim (0, 0) fun g => (g.key, g.own)
  { m with gates := m.gates ++ [⟨s, t, key.1, key.2⟩] }
/-- The marks after a call for final check `r` leaves the log `l` on side `s`. The new entries of the log are stored with
`r`. A stored share counts as written on side `s` if the log grew at a relay, or at a key generation where every new
entry records seven replies. -/
def Marks.logged (s : Bool) (r : ℕ) (relay : Bool) (l : List (Box.Tag G)) : Marks G :=
  let new := l.take (l.length - m.tags.countP fun y => m.sides.getD y.2.1 false = s)
  let wrote := new ≠ [] ∧ (relay ∨ ∃ g ∈ m.gates[r]?, g.task.kind matches .make _ ∧ ∀ y ∈ new, y.2.2.1.length = 7)
  { m with tags := new.map (fun y => (y.1, r, y.2.2)) ++ m.tags, recs := if wrote then s :: m.recs else m.recs }

/-- Applies `f` to the number of the stored share in a claim. The rest of the claim stays the same. -/
def onClaim (f : ℕ → ℕ) : Claim → Claim | .forged no y σ => .forged (f no) y σ | .found no s => .found (f no) s
/-- Applies `f` to the number of the stored share in a leak. The rest of the leak stays the same. -/
def onLeak (f : ℕ → ℕ) : Leak → Leak | .modP no y => .modP (f no) y | .modQ no y => .modQ (f no) y
end MoulinUnaided.Whole.Marking
