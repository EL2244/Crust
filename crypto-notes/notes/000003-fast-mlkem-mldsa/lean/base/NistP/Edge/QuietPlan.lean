import NistP.Edge.Texts
import NistP.Edge.QuietFind
import NistP.Edge.QuietSound
/-!
`quiet_plan K for P, entries, far, fixed` searches a plan `K` for the entries of the program `P` and proves `K.quiet`:
the entries satisfy `Quiet` if the functions `far` satisfy `Tame`.  The kernel checks the plan, in pieces of a bounded number of nodes.
-/
namespace NistP.Edge.Q
open Lean Elab Command

deriving instance ToExpr for Lay
deriving instance ToExpr for T
deriving instance ToExpr for Sig
deriving instance ToExpr for Plan

partial def nodes : Code → Nat
  | .set _ a | .cast _ _ a | .ret a | .load _ a | .alloca a => nodes a + 1
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b | .store _ a b | .call a b => nodes a + nodes b + 1
  | .ite a b c | .copy _ a b c | .fill a b c => nodes a + nodes b + nodes c + 1
  | .apart a b c d => nodes a + nodes b + nodes c + nodes d + 1
  | _ => 1

unsafe def valueImpl (α) [Inhabited α] [ToExpr α] (t : Term) : TermElabM α := do
  Meta.evalExpr α (toTypeExpr α) (← instantiateMVars (← Term.elabTermEnsuringType t (toTypeExpr α)))
@[implemented_by valueImpl] opaque value (α) [Inhabited α] [ToExpr α] (t : Term) : TermElabM α

elab "quiet_plan " k:ident " for " p:ident ", " es:term ", " far:term ", " fixed:term:max : command => do
  let P ← liftCoreM (programOf (← liftCoreM (realizeGlobalConstNoOverload p)))
  let (K, refused) := find P (← liftTermElabM (value (List String) far)) (← liftTermElabM (value (List String) fixed))
    (fun _ _ => none)
    (← liftTermElabM (value (List (String × List Nat)) es)) []
  unless refused.isEmpty do throwError "refused: {refused}"
  liftCoreM (addDef ((← getCurrNamespace) ++ k.getId) (mkConst ``Plan) (toExpr K) (compile := false))
  let mut cuts := #[0]
  let mut size := 0
  for ((f, F), i) in P.funcs.zipIdx do
    size := size + nodes F.body * ((K.sigs.lookup (key f)).getD []).length
    if size > 15000 || i + 1 == P.funcs.length then cuts := cuts.push (i + 1); size := 0
  let mut proof ← `(by decide +kernel)
  for (a, b) in (cuts.zip (cuts.extract 1)).reverse do
    let h := mkIdent (k.getId ++ Name.mkSimple s!"piece{a}")
    elabCommand (← `(theorem $h : ((Program.funcs $p |>.drop $(quote a)).take $(quote (b - a))).all (Plan.covers $p $k) = true := by decide +kernel))
    proof ← `(piece $(quote (b - a)) $h $proof)
  let all := mkIdent (k.getId ++ `covered)
  elabCommand (← `(theorem $all : (Program.funcs $p |>.drop 0).all (Plan.covers $p $k) = true := $proof))
  elabCommand (← `(theorem $(mkIdent (k.getId ++ `quiet)) {X : Outside → Prop} (h : Tame X $far $fixed) : ∀ e ∈ ($es : List (String × List Nat)), Quiet $p X e.1 e.2 $far :=
    quiet_pieces (K := $k) h $all (by decide +kernel)))

end NistP.Edge.Q
