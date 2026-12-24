import NistP.Routines.Adx521.MulPlain
/-!
Seeded faults for the checker of look-ups in lanes (`Word/Lanes`).
After a build: lake lean tools-machine/lanes_controls.lean.  Each line says what was changed and the verdict; the unchanged case passes.
-/
open NistP Isa NistP.Word Isa.Word

/-- The first statement from number `from'` on that `g` changes, changed. -/
def alter (f : Fn) (from' : Nat) (g : Stmt → Option Stmt) : Fn := Id.run do
  let some (i, s) := f.body.zipIdx.findSome? fun (s, i) => if i < from' then none else (g s).map (i, ·) | return f
  return { f with body := f.body.set i s }

def show' (what : String) (want got : Bool) : IO Unit := IO.println s!"{if want == got then "as expected" else "WRONG"}: {what}: {got}"

open Routines.Adx521.Mul in
#eval show IO Unit from do
  let (f, g) := (flatGroup, eight)
  let same (f g : Fn) (cs := cases) := Lanes.sameByLanes false f g cs
  show' "[k]P unchanged" true (same f g)
  show' "[k]P, a limb of 4p" false (same f (alter g 40 fun | .op .add a (.c c) z => some (.op .add a (.c (c + 1)) z) | _ => none))
  show' "[k]P, the place of a digit" false (same f (alter g 600 fun | .cat [⟨a, lo, 6⟩] => some (.cat [⟨a, lo + 1, 6⟩]) | _ => none))
  show' "[k]P, two entries exchanged" false (same f (alter g 700 fun | .sel i (a :: b :: r) => some (.sel i (b :: a :: r)) | _ => none))
  show' "[k]P, two results exchanged" false (same f { g with outs := (g.outs.set 0 g.outs[1]!).set 1 g.outs[0]! })
  show' "[k]P, a result left out of the cases" false (same f g (cases.map fun c => (c.1, c.2.filter (· != 20))))
  show' "[k]P, a slice of the code" false (same (alter f (f.body.length / 2) fun | .cat (⟨.n a, lo, len⟩ :: r) => some (.cat (⟨.n a, (lo + 8) % (65 - len), len⟩ :: r)) | _ => none) g)
