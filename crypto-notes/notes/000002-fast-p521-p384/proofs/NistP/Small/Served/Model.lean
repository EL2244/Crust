import NistP.Small.Check.MacroModel
import NistP.Kernel.Written
import NistP.Small.Dump.Ifma521
import NistP.Small.Dump.Neon384
/-! # Check/Macro.lean on the model of the glue, with controls -/
namespace NistP.Small.Model
open Dumps

/-- The check accepts the model. -/
#control accepted : [ifma521, { neon384 with form.fresh := false }].all (fun D => [(0, 0), (1, 0), (2, 0), (2, D.form.size), (5, 0), (3, 32)].all fun x => ok D x.1 x.2) = true

/-- Runs taken for others, or arguments out of place. -/
def seeded (D : Dump) (a n : Nat) (π : List Bool) (runs : Nat → Nat) (args : List Node → List Node) : Bool :=
  let g := glueFn D a n π
  D.pathOk a n (D.apiGiven n) (· ≤ ·) g.2.1 (fun i => (g.2.2 i).map runs) π { g.1 with body := g.1.body.map fun | .app f l k => .app f (if (g.2.2 f).isSome then args l else l) k | s => s }

/-- The check refuses injected faults. -/
#control refused : [seeded ifma521 2 32 [] (fun i => if i = 132 then 131 else i) id, seeded ifma521 0 0 [] id List.reverse, seeded ifma521 5 0 [true] (fun _ => 1) id,
    seeded ifma521 3 32 [true, true, true, false, true, true, true, true] (fun i => if i = 6 then 8 else i) id, seeded ifma521 3 32 [true, true, true, false, false, true, true] (fun i => if i = 13 then 4 else i) id,
    seeded ifma521 1 0 [true, true, true] id fun l => l.take 9 ++ l.take 9 ++ l.drop 18].any id = false

end NistP.Small.Model
