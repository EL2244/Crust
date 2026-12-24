import NistP.Kernel.Avx
import NistP.Entries.Shape
/-! # Rules for what the further orders of the code bring: routines with a shape -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Isa Isa.Core Isa.X86 Isa.Sym NistP.Entries

def shapeJob (s : Entries.Shape) (p : Program) (name : String) (j : Job) (r : Nat) : Job :=
  { s with low := (r + (72 - s.stack % 16)) % 64 }.job p name j

theorem found_of {s : Entries.Shape} {p name j g j0 j1 j2 j3 c0 c1 c2 c3}
    (e0 : shapeJob s p name j 0 = j0) (e1 : shapeJob s p name j 16 = j1) (e2 : shapeJob s p name j 32 = j2) (e3 : shapeJob s p name j 48 = j3)
    (h0 : check p j0 = some (c0, g)) (h1 : check p j1 = some (c1, g)) (h2 : check p j2 = some (c2, g)) (h3 : check p j3 = some (c3, g)) :
    s.found p name j g = [c0, c1, c2, c3] := by
  subst e0 e1 e2 e3
  simp only [shapeJob] at h0 h1 h2 h3
  simp only [Entries.Shape.found, List.filterMap_cons, List.filterMap_nil, h0, h1, h2, h3, Option.bind_some, if_true]

/-- The four runs of a routine with a shape. -/
unsafe def shapeHandler : Handler := fun _ g e => do
  let #[s, p, name, j, fn] := e.getAppArgs | return false
  let (some pn, true) := (p.constName?, fn.isConst) | return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  programTables pn
  let (pv, _) ← programOf pn
  let value (kind : String) (ty : Name) (o : Obj) : M Lean.Expr := do
    addValue (← freshName kind) (mkConst ty) (← quoteValue (mkConst ty) o).1 o
  let mut (js, cs, es, hs) := (#[], #[], #[], #[])
  for r in [0, 16, 32, 48] do
    let t := mkApp5 (mkConst ``shapeJob) s p name j (mkNatLit r)
    let J ← jobOf t
    let some (c, _) := check pv J | return false
    let jE ← value "job" ``Job (unsafeCast J)
    let cE ← value "contract" ``Contract (unsafeCast c)
    js := js.push jE; cs := cs.push cE
    es := es.push (← sameByRfl t jE); hs := hs.push (← proveCheck p jE cE fn)
  let l ← mkListLit (mkConst ``Contract) cs.toList
  let h ← addThm (← mkEq e l) (mkAppN (mkConst ``found_of) (#[s, p, name, j, fn] ++ js ++ cs ++ es ++ hs))
  if v.hasMVar then
    unless ← isDefEq v l do return false
    g.assign h
  else g.assign (← mkEqTrans h (← sameByRfl l v))
  return true

initialize handlers.modify (·.insert ``Entries.Shape.found (unsafe shapeHandler))

end NistP.Kernel
