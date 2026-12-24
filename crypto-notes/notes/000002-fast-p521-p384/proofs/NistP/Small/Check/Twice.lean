import NistP.Small.Check.Chain
import NistP.Small.Check.Way
/-! # Functions that branch once more, on their status (not trusted: Small/Rust/Twice.lean) -/
namespace NistP.Small
open Isa Isa.Sym

/-- The results of a way as overAims takes them: for a last test of the status, the tested word stands last. -/
def turnedOut (t : Nat) (w : List Bool) (outs : List Atom) : List Atom := if w.length = t then outs else outs.take t ++ (outs.drop (t + 1)).dropLast ++ [outs.getD t (.c 0)]
/-- Aims for the paths and for the ways on which the last test finds 0. -/
def lastAims (paths : List (List Bool)) (aims : List Bool → List Atom → List Aim) (π : List Bool) (outs : List Atom) : List Aim :=
  if paths.contains π then aims π outs else if π.getLast? = some false then aims π.dropLast (turnedOut (π.length - 1) π outs) else []
def catOf (r : Rev) : Atom → Option (List Slice)
  | .n i => r.findSome? fun | (j, .cat l) => if i = j then some l else none | _ => none
  | _ => none
/-- The same node below next, or the same slices of such nodes, among the statements r and s -/
def sameCells (r s : Rev) (next : Nat) : List Atom → List Atom → Bool
  | [], [] => true
  | x :: l, y :: m => (x == y && below next [x] || (catOf r x).any fun c => catOf s y == some c && below next (c.map (·.src))) && sameCells r s next l m
  | _, _ => false
/-- One way, or two that have the same statements but for the newest i and j: one returns 0, the other 1 with k zeros or the same cells. -/
def twiceAt (ws : List Way) (paths : List (List Bool)) (k : Nat) (π : List Bool) : Nat × Option (Nat × Nat × Nat) → Bool
  | (n, none) => ws[n]?.any (·.π == π)
  | (n, some (m, i, j)) => ws[n]?.any fun a => ws[m]?.any fun b =>
    let t := π.length
    let next := nextOf a.base (a.rev.drop i)
    a.π == π ++ [false] && b.π == π ++ [true] && !paths.contains a.π && a.tests == b.tests && Nat.beq a.base b.base && sameRev (a.rev.drop i) (b.rev.drop j) && below next (a.tests.flatMap sources) &&
      a.outs.length == t + k + 2 && lastWord a.outs == some 0 &&
      (b.outs.drop (t + 1) == .replicate k (.c 0) ++ [.c 1] || sameCells (a.rev.take i) (b.rev.take j) next ((a.outs.drop (t + 1)).dropLast ++ [.c 1]) (b.outs.drop (t + 1)))
def bothEnds (paths : List (List Bool)) (k : Nat) (ws : List Way) (h : List (Nat × Option (Nat × Nat × Nat))) : Bool :=
  paths.length == h.length && (paths.zip h).all fun x => twiceAt ws paths k x.1 x.2

/-- The numbers (a search). -/
def twins (paths : List (List Bool)) (ws : List Way) : List (Nat × Option (Nat × Nat × Nat)) := paths.map fun π =>
  let at' (π : List Bool) := ws.findIdx (·.π == π)
  if at' π < ws.length then (at' π, none) else
    let (a, b) := (ws[at' (π ++ [false])]!.rev, ws[at' (π ++ [true])]!.rev)
    let m := ((a.reverse.zip b.reverse).takeWhile fun x => x.1.1 == x.2.1 && x.1.2.same x.2.2).length
    (at' (π ++ [false]), some (at' (π ++ [true]), a.length - m, b.length - m))

end NistP.Small
