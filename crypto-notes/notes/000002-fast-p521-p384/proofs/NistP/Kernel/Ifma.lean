import NistP.Kernel.Runs
import NistP.Kernel.EitherSound
/-! # The executor's run as a loop -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Isa Isa.Sym

/-- Provers that take a statement as a whole, if it is of their kind. -/
initialize wholes : IO.Ref (Array (Lean.Expr → M (Option Lean.Expr))) ← IO.mkRef #[]

def plainStep (g : Cfg) (x : St × Guard) : Option (St × Guard) := stepG g x.1 x.2

theorem iter_plain {g} : ∀ n x, iter (plainStep g) n x = runG g n x.1 x.2
  | 0, _ => rfl
  | n + 1, x => by
    simp only [iter, runG, plainStep]
    cases stepG g x.1 x.2 with
    | none => rfl
    | some y => exact iter_plain n y

@[kernel_rule] theorem runG_rule {g n S G r} (h : iter (plainStep g) n (S, G) = r) : runG g n S G = r := h ▸ (iter_plain n (S, G)).symm

kernelize plainStep

kernelize Word.Lanes.sameEither

theorem either_left {f g groups} (h : Word.Lanes.sameByConsts f g groups = true) : Word.Lanes.sameEither f g groups = true := by
  simp [Word.Lanes.sameEither, h]
theorem either_right {f g groups} (h : Word.sameByCases f g groups = true) : Word.Lanes.sameEither f g groups = true := by
  simp [Word.Lanes.sameEither, h]

/-- The side that holds. -/
unsafe def eitherHandler : Handler := fun prove g e => do
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let (o, cost) ← costOf (mkConst ``Bool) (mkAppN (mkConst ``Word.Lanes.sameByConsts) e.getAppArgs)
  let left : Bool := unsafeCast o
  if left && cost < kernel.budget.get (← getOptions) then return false
  unless ← isDefEq v (mkConst ``true) do return false
  let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst (if left then ``Word.Lanes.sameByConsts else ``Word.sameByCases)) e.getAppArgs) v)
  prove h.mvarId!
  g.assign (mkAppN (mkConst (if left then ``either_left else ``either_right)) (e.getAppArgs.push (← instantiateMVars h)))
  return true

initialize handlers.modify (·.insert ``Word.Lanes.sameEither (unsafe eitherHandler))

/-! ## Tables of functions, entry by entry -/

def wfStep : Nat × List Stmt → Option (Nat × List Stmt)
  | (_, []) => none
  | (i, s :: r) => bif s.atoms.all (·.lt i) then some (i + s.width, r) else none

theorem iter_wf : ∀ {l : List Stmt} {i s}, iter wfStep l.length (i, l) = some s → wfBody i l = true
  | [], _, _, _ => rfl
  | x :: r, i, s, h => by
    simp only [List.length_cons, iter, wfStep, wfBody] at h ⊢
    cases c : x.atoms.all (·.lt i) <;> rw [c] at h
    · cases h
    · exact iter_wf h

@[kernel_rule] theorem wfBody_rule {i l s} (h : iter wfStep l.length (i, l) = some s) : wfBody i l = true := iter_wf h

def entryWf (k : Nat) (f : Fn) : Bool := wfBody f.nIn f.body && Word.callsBelow k f.body

theorem table_none {k k' r} (e : k + 1 = k') (h : Word.wfTable k' r = true) : Word.wfTable k (none :: r) = true := by
  subst e; exact h
theorem table_some {k k' f r} (e : k + 1 = k') (a : entryWf k f = true) (h : Word.wfTable k' r = true) :
    Word.wfTable k (some f :: r) = true := by subst e; exact and_rule a h

kernelize wfStep
kernelize entryWf

unsafe def tableOfFns : Handler := fun prove g e => do
  let #[k, t] := e.getAppArgs | return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isConstOf ``true do return false
  unless ← isValue t do
    firstArg prove g ty v t (.lam `x (← inferType t) (mkApp2 e.getAppFn k (.bvar 0)) .default)
    return true
  let nat := mkConst ``Nat
  let mut i : Nat := unsafeCast (← evalObj nat k)
  let mut (cur, at') := (t, k)
  let mut steps := #[]
  repeat
    let (``List.cons, #[_, x, r]) := (← whnfD cur).getAppFnArgs | break
    let next := mkRawNatLit (i + 1)
    let plus := mkApp2 (mkConst ``Eq.refl [1]) nat next
    match (← whnfD x).getAppFnArgs with
    | (``Option.some, #[_, f]) =>
      let l := mkApp2 (mkConst ``entryWf) (mkRawNatLit i) f
      alignConsts f
      let fn : Fn := unsafeCast (← evalObj (mkConst ``Fn) f)
      measured.modify (·.insert l (unsafeCast true, fn.body.foldl (fun n s => n + 4 + s.atoms.length) 0))
      let h ← mkFreshExprMVar (← mkEq l v)
      prove h.mvarId!
      steps := steps.push (mkAppN (mkConst ``table_some) #[at', next, f, r, plus, ← instantiateMVars h])
    | _ => steps := steps.push (mkAppN (mkConst ``table_none) #[at', next, r, plus])
    (cur, at', i) := (r, next, i + 1)
  g.assign (← addThm (← mkEq e v) (steps.foldr mkApp (← mkEqRefl v)))
  return true

initialize handlers.modify (·.insert ``Word.wfTable (unsafe tableOfFns))

/-- One step of a schedule is not a loop again. -/
unsafe def oneStep : Handler := fun _ g e => do
  let some l := e.getAppArgs[5]? | return false
  let (``List.cons, #[_, _, r]) := l.getAppFnArgs | return false
  unless r.isAppOf ``List.nil do return false
  kernelRfl g
  return true

initialize handlers.modify (·.insert ``Sched.checkSteps (unsafe oneStep))

end NistP.Kernel
