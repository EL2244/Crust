import NistP.Kernel.For.Chain
import NistP.Small.Check.Pairs
import NistP.Small.Seam.Sound
/-! # table and pick of the fields in the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab NistP.Small

/-- Values of terms that recur are kept. -/
unsafe def kept (e : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
  let st ← readThe (IO.Ref Store)
  if let some r := (← st.get).proved[e]? then return r
  let (x, h) ← evaluated e
  let h ← addThm (← mkEq e x) h
  st.modify fun s => { s with proved := s.proved.insert e (x, h) }
  return (x, h)

def _root_.NistP.Small.Seam.lawsAt (laws : List (ℕ × List Pair)) (g : ℕ) : List Pair := (laws.lookup g).getD []

unsafe def seamStatement (g : MVarId) (t : Lean.Expr) : M Bool := do
  match t.getAppFnArgs with
  | (``Seam.Laws, #[T, laws]) =>
    let ((T', a), (l, b)) := (← evaluated T, ← evaluated laws)
    let (inl, c) ← evaluated (mkApp3 (mkConst ``Word.pickTable) (.lam `i (mkConst ``Nat) (mkConst ``true) .default) T' (mkRawNatLit 0))
    let w ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``Word.wfTable) (mkRawNatLit 0) T') (mkConst ``true))
    kernelDecide w.mvarId!
    let p := Lean.Expr.lam `L (mkConst ``Pair) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp3 (mkConst ``Pair.ok) inl (mkRawNatLit 40) (.bvar 0)) (mkConst ``true)) .default
    g.assign (mkAppN (mkConst ``Seam.Laws.of) #[T, laws, T', l, inl, a, b, ← instantiateMVars w, c, ← members (mkConst ``Pair) p l])
    return true
  | (``Seam.Seen, #[P, laws, x]) =>
    let ((l, a), (x', b)) := (← kept laws, ← evaluated x)
    let h ← mkFreshExprMVar (← instantiateForall (← inferType (mkConst ``Seam.Seen.of)) #[P, laws, x, l, x', a, b]).bindingDomain!
    let ways := mkApp (mkConst ``List [0]) (mkConst ``Way)
    let search ← withLocalDeclD `ws ways fun ws => do
      mkLambdaFVars #[ws] (← mkAppM ``Prod.fst #[mkApp3 (mkConst ``Plot.sightHints) (mkApp (mkConst ``Plot.listed) l) x' ws])
    proveWays h.mvarId! (toExpr [[([] : List Bool)]]) search
    g.assign (mkAppN (mkConst ``Seam.Seen.of) #[P, laws, x, l, x', a, b, ← instantiateMVars h])
    return true
  | _ => return false

initialize statements.modify (·.push (unsafe seamStatement))

end NistP.Kernel
