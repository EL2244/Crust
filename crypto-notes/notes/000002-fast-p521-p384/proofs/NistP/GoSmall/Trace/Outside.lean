import NistP.GoSmall.Trace.Kernel
/-! # `outside_value`: the set of cells beside the elements, one element at a time (not trusted) -/
namespace NistP.GoSmall.Trace
open Lean Meta Elab NistP.Kernel Isa.Kernel

def without (s : Bits) (x : Src) : Option Bits := forced (x.cells.foldl (Bits.put · · false) s) some

theorem outside_of {a n l l' v} (e : l = l') (h : l'.foldlM without (Bits.more 0 a n) = some v) : outside a n l = v := by
  subst e
  unfold outside
  generalize Bits.more 0 a n = s at h
  induction l generalizing s with
  | nil => exact Option.some.inj h
  | cons x r ih => rw [List.flatMap_cons, List.foldl_append]; exact ih _ h

theorem keeps_value {L out v} {t : Tree} (e : out = v) (h : t.keeps L v = true) : t.keeps L out = true := e ▸ h

elab "outside_value" : tactic => do
  noAsync
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| Tactic.liftMetaTactic1 fun g => do
    let (``Eq, #[_, e, _]) := (← instantiateMVars (← g.getType)).headBeta.getAppFnArgs | throwError "not an equation"
    let (``Tree.keeps, #[L, out, t]) := e.getAppFnArgs | throwError "not keeps"
    let (``outside, #[a, n, l]) := out.getAppFnArgs | throwError "not outside"
    let rest ← mkFreshExprMVar none
    M.run do
      let (l', x) ← unsafe valueOf l
      let (v, y) ← unsafe fold (mkConst ``without) (mkApp3 (mkConst ``Bits.more) (mkNatLit 0) a n) l'
      rest.mvarId!.setType (← mkEq (mkApp3 (mkConst ``Tree.keeps) L v t) (mkConst ``true))
      g.assign (mkAppN (mkConst ``keeps_value) #[L, out, v, t, mkAppN (mkConst ``outside_of) #[a, n, l, l', v, x, y], rest])
    pure rest.mvarId!

end NistP.GoSmall.Trace
