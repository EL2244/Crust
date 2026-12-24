import NistP.Kernel.All
import NistP.Kernel.ThreeSound
import NistP.Cores.P521AdxBase.CasesSound
/-! # Table lookups by `tbl`, all cases at once -/
namespace NistP.Word.Lanes
open Isa.Word
open Lean Meta NistP.Kernel Isa.Kernel Isa Isa.Sym

/-- An index of five bits finds an alternative. -/
def padSel : Stmt → Stmt
  | .sel x alts => .sel x (alts ++ .replicate (32 - alts.length) (.c 0))
  | s => s

theorem exec_padSel (fn v) (s : Stmt) : Stmt.exec fn v (padSel s) = Stmt.exec fn v s := by
  cases s <;> try rfl
  rename_i x alts
  simp only [padSel, Stmt.exec, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; split <;> rfl

def padded (f : Fn) : Option Prep := prep (unsign ⟨f.nIn, f.body.map padSel, f.outs⟩)

theorem padded_sound {f P bits outs T} (hp : padded f = some P) (e : constT P bits outs T = true) (F : Calls) (x : List W) :
    T (catNat (x.getD · 0) (bits.map (·.slice))) (outs.map ((f.eval F x).getD · 0)) = true := by
  have := constT_sound hp e F x
  rw [unsign_eval] at this
  simpa only [Fn.eval, Fn.nodes, List.foldl_map, exec_padSel] using this

def constWide (f : Fn) (bits : List Bits) (outs : List Nat) (T : Nat → List W → Bool) : Bool := (padded f).any (constT · bits outs T)

def constAll (f : Fn) (bits : List Bits) (outs : List Nat) (T : Nat → List W → Bool) : Bool := constWide f bits outs T || constCases f bits outs T

theorem constAll_sound {F f bits outs T} (e : constAll f bits outs T = true) (x : List W) :
    T (catNat (x.getD · 0) (bits.map (·.slice))) (outs.map ((f.eval F x).getD · 0)) = true := by
  refine (Bool.or_eq_true_iff.1 e).elim (fun e => ?_) (constCases_sound · x)
  obtain ⟨P, hp, h⟩ := (Option.any_eq_true ..).mp e
  exact padded_sound hp h F x

theorem all_left {f bits outs T} (h : constWide f bits outs T = true) : constAll f bits outs T = true := by simp [constAll, h]
theorem all_right {f bits outs T} (h : constCases f bits outs T = true) : constAll f bits outs T = true := by simp [constAll, h]

/-- The tables of the function come first, once for all look-ups. -/
unsafe def tablesFirst : Handler := fun prove g e => do
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let some u ← unfoldDefinition? e (ignoreTransparency := true) | return false
  firstArg prove g ty v u.appArg! (.lam `x (← inferType u.appArg!) (.app u.appFn! (.bvar 0)) .default)
  return true

/-- The side that holds. -/
unsafe def sideFirst : Handler := fun prove g e => do
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let left : Bool := unsafeCast (← costOf ty (mkAppN (mkConst ``constWide) e.getAppArgs)).1
  unless ← isDefEq v (mkConst ``true) do return false
  let h ← mkFreshExprMVar (← mkEq (mkAppN (mkConst (if left then ``constWide else ``constCases)) e.getAppArgs) v)
  prove h.mvarId!
  g.assign (mkAppN (mkConst (if left then ``all_left else ``all_right)) (e.getAppArgs.push (← instantiateMVars h)))
  return true

initialize handlers.modify fun m => (m.insert ``constWide (unsafe tablesFirst)).insert ``constAll (unsafe sideFirst)

end NistP.Word.Lanes
