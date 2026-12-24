import Proof.Routine.Extract
/-! # Two extracted functions are equal, piece by piece -/
namespace PQ
open Isa Isa.Sym Lean Elab Command Meta

/-- `same_fn a b` proves `b.same : a = b`. -/
elab "same_fn " a:ident b:ident : command => liftTermElabM do
  let (a, b) := (← realizeGlobalConstNoOverload a, ← realizeGlobalConstNoOverload b)
  let part (n : Name) (i : Nat) := n ++ Name.mkSimple s!"part{i}"
  let lty := mkApp (mkConst ``List [0]) (mkConst ``Stmt)
  let step (name x y : Name) (ty : Expr) (next : Option (Name × Name × Name)) : MetaM Unit := do
    let value ← match next with
      | none => mkEqRefl (mkConst x)
      | some (u, v, h) =>
        let body := (← getConstInfo x).value!.replace fun e => if e.isConstOf u then some (.bvar 0) else none
        pure (mkApp6 (mkConst ``congrArg [1, 1]) lty ty (mkConst u) (mkConst v) (.lam `t lty body .default) (mkConst h))
    addDeep <| .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) ty (mkConst x) (mkConst y), value }
  let env ← getEnv
  let mut next := none
  for i in ((List.range 100000).takeWhile fun i => env.contains (part a i)).reverse do
    let name := part b i ++ `same
    step name (part a i) (part b i) lty next
    next := some (part a i, part b i, name)
  step (b ++ `same) a b (mkConst ``Fn) next

end PQ
