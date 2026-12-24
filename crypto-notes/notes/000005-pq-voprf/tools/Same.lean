/- lean --run Same.lean MODULE A B DIR: the compiled files A and B are equal but for the linters' log, which names the directory of the build,
and the names of bound variables in proofs and in equations that Lean derives, which can depend on the thread that asks first. -/
import Lean
open Lean

partial def level : Level → Level → Bool
  | a@(.succ x), b@(.succ y) => a.data == b.data && level x y
  | a@(.max x u), b@(.max y v) | a@(.imax x u), b@(.imax y v) => a.data == b.data && level x y && level u v
  | a, b => a.data == b.data && a == b

/-- Equal terms with equal cached data and binder kinds. -/
unsafe def same (names : Bool) (a b : Expr) : Bool := Id.run do
  let mut todo := #[(a, b)]
  let mut seen : Std.HashSet (USize × USize) := {}
  while !todo.isEmpty do
    let (a, b) := todo.back!
    todo := todo.pop
    if seen.contains (ptrAddrUnsafe a, ptrAddrUnsafe b) then continue
    seen := seen.insert (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if a.data != b.data then return false
    match a, b with
    | .app f x, .app g y => todo := todo.push (f, g) |>.push (x, y)
    | .lam n t x i, .lam m u y j | .forallE n t x i, .forallE m u y j =>
      if i != j || names && n != m then return false
      todo := todo.push (t, u) |>.push (x, y)
    | .letE n t v x d, .letE m u w y e =>
      if d != e || names && n != m then return false
      todo := todo.push (t, u) |>.push (v, w) |>.push (x, y)
    | .mdata d x, .mdata e y => if d.entries != e.entries then return false else todo := todo.push (x, y)
    | .proj n i x, .proj m j y => if n != m || i != j then return false else todo := todo.push (x, y)
    | .sort u, .sort v => if !level u v then return false
    | .const n us, .const m vs => if n != m || us.length != vs.length || !(us.zip vs).all (fun (u, v) => level u v) then return false
    | _, _ => if a != b then return false
  return true

unsafe def main (args : List String) : IO UInt32 := do
  let [m, a, b, dir] := args | return 2
  let plain (f to : String) := do
    let (d, _) ← readModuleData f
    let (thms, rest) := d.constants.partition (· matches .thmInfo _)
    saveModuleData s!"{dir}/{to}" m.toName { d with constants := rest, entries := d.entries.filter (·.1 != `Lean.Linter.lintLogExt) }
    return ((← IO.FS.readBinFile s!"{dir}/{to}", d.constants.map (·.name)), thms)
  let derived (n : Name) := n.isInternalDetail || n matches .str _ "eq_def" | .str _ "eq_unfold" | .str _ "congr_simp"
  let ((x, s), (y, t)) := (← plain a "a", ← plain b "b")
  let ok := x == y && s.size == t.size && (s.zip t).all fun
    | (.thmInfo s, .thmInfo t) => s.levelParams == t.levelParams && s.all == t.all && same (!derived s.name) s.type t.type && same false s.value t.value
    | _ => false
  return if ok then 0 else 1
