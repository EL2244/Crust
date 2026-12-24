import Isa.Sym.Extract
/-!
# Long evaluations, spread over modules

A command states an equation that the kernel is to check by evaluation with `later`, and ends with `assuming`, which proves `N.of`: the equations
imply the result. `kernel_part j k N..` proves every k-th equation from number j on, and `kernel_join N..` proves each `N`.
-/
namespace PQ
open Lean Elab Command Meta

initialize pending : IO.Ref (Array Expr) ← IO.mkRef #[]

/-- Stands for the theorem `name : a = b`. -/
def later (name : Name) (a b : Expr) : MetaM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b) name
  pending.modify (·.push m)
  pure m

def assuming (name : Name) (type value : Expr) : MetaM Unit := do
  let l ← pending.modifyGet (·, #[])
  Isa.Sym.addDeep <| .thmDecl
    { name := name ++ `of, levelParams := [], type := ← mkForallFVars l type (binderInfoForMVars := .default), value := ← mkLambdaFVars l value }

partial def premises : Expr → List (Name × Expr)
  | .forallE n t b _ => if t.isEq && !n.hasMacroScopes && !n.isAtomic then (n, t) :: premises b else []
  | _ => []

def premisesOf (n : Ident) : CommandElabM (Name × Expr × List (Name × Expr)) := do
  let n := (← getCurrNamespace) ++ n.getId
  let t := (← getConstInfo (n ++ `of)).type
  pure (n, t, premises t)

elab "kernel_part " j:num k:num l:ident+ : command => do
  let all := (← l.toList.mapM premisesOf).flatMap (·.2.2)
  for ((name, type), i) in all.zipIdx do
    if i % k.getNat = j.getNat then
      let value := mkApp2 (mkConst ``Eq.refl type.getAppFn.constLevels!) (type.getArg! 0) (type.getArg! 2)
      liftCoreM <| withOptions (Elab.async.set · false) <| Isa.Sym.addDeep <| .thmDecl { name, levelParams := [], type, value }

elab "kernel_join " l:ident+ : command => do
  for n in l do
    let (name, t, p) ← premisesOf n
    let type := p.foldl (fun t _ => t.bindingBody!) t
    liftCoreM <| Isa.Sym.addDeep <| .thmDecl { name, levelParams := [], type, value := mkAppN (mkConst (name ++ `of)) (p.toArray.map (mkConst ·.1)) }

end PQ
