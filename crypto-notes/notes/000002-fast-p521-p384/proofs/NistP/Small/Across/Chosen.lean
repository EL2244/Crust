import NistP.Small.Across.Stand
import NistP.Small.Served.Obeys
import NistP.Small.Check.Routine
/-! # PACE in the runs of a curve that has routines -/
namespace NistP.Small.Across

/-- The values of PACE that all runs with the program of r have (99: END 1 alone) -/
def common (D : Dump) (paces : Nat → List Nat) (r : Run) : List Nat :=
  let l := ((99 :: D.numbers).filter fun i => (if i = 99 then [256] else (D.runOf i).prog) == r.prog).map paces
  (l.headD []).filter fun v => l.all (·.contains v)

/-- The values below n -/
def below (n : Nat) (paces : Nat → List Nat) (i : Nat) : List Nat := (paces i).filter (· < n)

/-- Runs on secrets are those with an output, where the depth of the stack turns on it. -/
def level (l : List Nat) (secret : Bool) (out : Nat) : Bool := secret == (out != 0) || let r : Run := { prog := l, consts := [] }; !X86.routed r && !r.asksChoice && (decode (l.getLastD 0)).n < 2

/-- Run i may be started at the values paces i. -/
@[reducible] def Paces.routed (D : Dump) (paces : Nat → List Nat) : Paces where
  of r := if r.want.isEmpty && !r.secret || common D paces r == [] then List.range 16 else common D paces r
  piece := List.range 16
  some r := by split <;> simp_all
  pieces _ _ := rfl
  even := level
  wipes := by decide
  cells _ := rfl

end NistP.Small.Across
