import NistP.GoSmall.Seam.Tidy
import NistP.GoSmall.Trace.Kernel
import NistP.GoSmall.Trace.Link.Fine
/-! # `tidy`, for the calls of a tree -/
namespace NistP.GoSmall.Seam
open Lean Meta Elab NistP.Kernel Isa.Kernel Trace Trace.Link

def tidied (arm : Bool) (g : Call → Bool) (k : Call) : Bool := g k && tidy arm k

theorem all_tidied {arm g} {l : List Call} (a : l.all g = true) (b : l.all (tidy arm) = true) : l.all (tidied arm g) = true :=
  List.all_eq_true.2 fun k hk => by rw [tidied, List.all_eq_true.1 a k hk, List.all_eq_true.1 b k hk]; rfl

theorem onWords {F C} (h : Pair C F) (lanes : Bool) {files : Ssa.Source} {arm} (T : Total F.vec C.p) (c : files.good = tidied arm (fine C.toParams F lanes)) : OnWords h lanes files := by
  rintro main keep out inputs ι P Q sh ⟨t, e, g⟩
  have f (k) (hk : k ∈ t.calls) : covered C.toParams F lanes sizes k ∧ sound C.toParams F lanes k := by
    have := List.all_eq_true.1 e.2 k hk
    simp only [c, tidied, fine, Bool.and_eq_true] at this
    exact this.1.1
  exact ⟨t, e, (met T _ Q sh).imp fun _ H k hk => H k (f k hk).2,
    fun Φ d => g (impl h lanes) rfl Φ fun k hk => meets (by push_cast; rfl) (f k hk).1 (d k hk)⟩

unsafe def tidyTree (g t : Lean.Expr) : Isa.Kernel.M Lean.Expr := do
  let list (a : Lean.Expr) := do
    let (u, x) ← fold (mkApp (mkConst ``test) g) (mkConst ``Unit.unit) a
    pure (mkApp4 (mkConst ``all_of_fold) g a u x)
  addThm (← mkEq (← mkAppM ``List.all #[mkApp (mkConst ``Tree.calls) t, g]) (mkConst ``true)) (← match ← node t with
    | (``Tree.ret, #[a, v]) => do pure (mkApp4 (mkConst ``Link.calls_ret) g a v (← list a))
    | (``Tree.fork, #[a, h, y, n]) => do pure (mkAppN (mkConst ``Link.calls_fork) #[g, a, h, y, n, ← list a, ← tidyTree g y, ← tidyTree g n])
    | _ => mkEqRefl (mkConst ``true))

elab "tidy_decide" : tactic => do
  noAsync
  unfolded.set {}
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| Tactic.liftMetaFinishingTactic fun g => do
    let (``Eq, #[_, e, _]) := (← instantiateMVars (← g.getType)).headBeta.getAppFnArgs | throwError "not an equation"
    let (``List.all, #[_, l, f]) := e.getAppFnArgs | throwError "not all"
    let (``Tree.calls, #[t]) := l.getAppFnArgs | throwError "not calls"
    M.run do g.assign (← unsafe tidyTree f t)

copies tidy

end NistP.GoSmall.Seam
