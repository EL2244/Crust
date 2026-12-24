import NistP.Formulas.Slp

/-!
# Schedules in rounds

A *round* is a set of multiplications and squarings that do not depend on one another, so that a machine with `width`
multipliers (lanes of a vector, or independent chains in a pipeline) makes them side by side. A `Schedule` assigns a
round to each line of a straight-line program that has a multiplication, and `Schedule.fits` checks it. Additions and
multiplications by literal numbers or constant inputs take no slot. What a passed check means is proved in `RoundsSound.lean`.
This file needs no library beyond Lean's core.
-/
namespace NistP

namespace Expr
variable (free : List Nat)

/-- The expression depends on the constant inputs `free` (such as 1/2) only. -/
def isConst : Expr → Bool
  | var i => free.contains i
  | const _ => true
  | add a b | sub a b | mul a b => a.isConst && b.isConst
  | neg a | smul _ a | sq a => a.isConst

/-- The number of multiplications of two values that are not constants. -/
def muls : Expr → Nat
  | var _ | const _ => 0
  | add a b | sub a b => a.muls + b.muls
  | mul a b => a.muls + b.muls + (if a.isConst free || b.isConst free then 0 else 1)
  | neg a | smul _ a | sq a => a.muls

/-- The number of squares of values that are not constants. -/
def sqs : Expr → Nat
  | var _ | const _ => 0
  | add a b | sub a b | mul a b => a.sqs + b.sqs
  | neg a | smul _ a => a.sqs
  | sq a => a.sqs + (if a.isConst free then 0 else 1)

/-- The number of slots that the expression takes in a round. -/
def places (e : Expr) : Nat := e.muls free + e.sqs free

/-- The longest chain of multiplications and squarings inside the expression. -/
def nesting : Expr → Nat
  | var _ | const _ => 0
  | add a b | sub a b => max a.nesting b.nesting
  | mul a b => max a.nesting b.nesting + (if a.isConst free || b.isConst free then 0 else 1)
  | neg a | smul _ a => a.nesting
  | sq a => a.nesting + (if a.isConst free then 0 else 1)

/-- The variables that the expression reads. -/
def reads : Expr → List Nat
  | var i => [i]
  | const _ => []
  | add a b | sub a b | mul a b => a.reads ++ b.reads
  | neg a | smul _ a | sq a => a.reads

end Expr

/-- The later of two times; `none` is "at any time". -/
def later : Option Int → Option Int → Option Int
  | none, t | t, none => t
  | some a, some b => some (max a b)

structure Schedule where
  /-- products a round -/
  width : Nat
  /-- rounds (of one turn, if the program is the body of a loop) -/
  depth : Nat
  /-- the round of each line; not read for lines without a product -/
  marks : List Int
  /-- the last `consts` inputs are constants (such as 1/2) -/
  consts : Nat := 0
  /-- `none`: the program stands alone, its inputs are there before round 1 and its rounds are `1 .. depth`.
  `some l`: it is the body of a loop whose turns start `depth` rounds apart and overlap. Every result is fed back:
  input `k` is result `k` of the turn before, and is there after round `l[k]`, counted as the marks of this turn are
  (both may be negative). The other inputs are there at any time. -/
  loop : Option (List Int) := none

namespace Schedule
variable (s : Schedule)

/-- The inputs that are constants. -/
def free (nIn : Nat) : List Nat := List.range' (nIn - s.consts) s.consts

/-- The round after which each input is there. -/
def start (nIn : Nat) : List (Option Int) := (List.range nIn).map fun i => (s.loop.getD [])[i]?

/-- The rounds after which all variables are there, or `none` if a line reads a variable that does not exist yet, has
products that depend on one another, or stands in a round in which an operand is not ready. -/
def times (free : List Nat) : List (Option Int) → List Expr → List Int → Option (List (Option Int))
  | ts, [], [] => some ts
  | ts, e :: es, r :: rs =>
    let t := (e.reads.map fun i => ts.getD i none).foldl later none
    if e.reads.all (· < ts.length) then
      if e.nesting free = 0 then times free (ts ++ [t]) es rs
      else if e.nesting free = 1 ∧ t.all (· < r) then times free (ts ++ [some r]) es rs
      else none
    else none
  | _, _, _ => none

/-- The number of multiplications and squarings whose round is `k` modulo the depth. -/
def fill (p : Slp) (k : Int) : Nat :=
  ((p.lines.zip s.marks).map fun (e, r) => if (r - k) % s.depth = 0 then e.places (s.free p.nIn) else 0).sum

/-- For a program that stands alone, all multiplications are in the rounds `1 .. depth`. For a loop, each result is ready
when the next turn wants it; `ts` are the times of the variables. -/
def closes (p : Slp) (ts : List (Option Int)) : Bool :=
  match s.loop with
  | none => (p.lines.zip s.marks).all fun (e, r) => e.places (s.free p.nIn) == 0 || (0 < r && r ≤ s.depth)
  | some l => l.length == p.outs.length && (p.outs.zip l).all fun (v, t) => (ts.getD v none).all (· - s.depth ≤ t)

/-- The schedule is possible, no round has more than `width` products and squares, and the program has `m` products
and `q` squares. -/
def fits (p : Slp) (m q : Nat) : Bool :=
  match times (s.free p.nIn) (s.start p.nIn) p.lines s.marks with
  | none => false
  | some ts =>
    0 < s.depth && (s.loop.getD []).length + s.consts ≤ p.nIn && p.outs.all (· < ts.length) && s.closes p ts &&
    (List.range s.depth).all (fun k => s.fill p k ≤ s.width) &&
    (p.lines.map (·.muls (s.free p.nIn))).sum == m && (p.lines.map (·.sqs (s.free p.nIn))).sum == q

end Schedule

/-- `x^2`, `y^2`, then their product: two rounds of two. -/
private def demo : Slp := ⟨2, [.sq (.var 0), .sq (.var 1), .mul (.var 2) (.var 3)], [4]⟩
example : ({ width := 2, depth := 2, marks := [1, 1, 2] } : Schedule).fits demo 1 2 = true := by decide
example : ({ width := 3, depth := 1, marks := [1, 1, 1] } : Schedule).fits demo 1 2 = false := by decide
example : ({ width := 1, depth := 2, marks := [1, 1, 2] } : Schedule).fits demo 1 2 = false := by decide
example : ({ width := 3, depth := 1, marks := [1, 1, 2] } : Schedule).fits demo 1 2 = false := by decide
/-- As a loop in which the result is the next `x`: the square of `y` may be made a round early, in the turn before;
turns may not start every round; the result cannot be left out of the loop. -/
example : ({ width := 2, depth := 2, marks := [1, 0, 2], loop := some [0] } : Schedule).fits demo 1 2 = true := by decide
example : ({ width := 3, depth := 1, marks := [1, 1, 2], loop := some [0] } : Schedule).fits demo 1 2 = false := by decide
example : ({ width := 3, depth := 1, marks := [1, 1, 2], loop := some [1] } : Schedule).fits demo 1 2 = false := by decide
example : ({ width := 3, depth := 1, marks := [1, 1, 2], loop := some [] } : Schedule).fits demo 1 2 = false := by decide
/-- An input that is fed back is no constant. -/
example : ({ width := 1, depth := 1, marks := [0, 0, 1], consts := 2 } : Schedule).fits demo 1 0 = true := by decide
example : ({ width := 1, depth := 1, marks := [0, 0, 1], consts := 2, loop := some [0] } : Schedule).fits demo 1 0 = false := by
  decide

end NistP
