import NistP.GoSmall.Check.IncludeWords
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The parser in the kernel.  Not trusted. -/
namespace NistP.GoSmall.Words
open Isa.Kernel

def readStep (funcs : List Decl) : Known × List Copy → Option (Known × List Copy)
  | (K, c :: r) => match funcs[c.func]?.elim (throw "function") (function K · c.static c.fixed) with | .ok K => some (K, r) | .error _ => none
  | _ => none

theorem iter_read {funcs} : ∀ {l K s}, iter (readStep funcs) l.length (K, l) = some s →
    l.foldlM (fun K (c : Copy) => funcs[c.func]?.elim (throw "function") (function K · c.static c.fixed)) K = .ok s.1
  | [], _, _, h => by cases h; rfl
  | c :: r, K, s, h => by
    simp only [List.length_cons, iter, readStep] at h
    rw [List.foldlM_cons]
    split at h
    · rename_i e; split at e
      · rename_i q; cases e; rw [q]; exact iter_read h
      · cases e
    · cases h

@[kernel_rule] theorem program_rule {P : Package} {vars copies K s r}
    (a : (vars.foldlM (fun K (i : Nat) => P.vars[i]?.elim (throw "variable") (global K)) {} : Except String Known).toOption = some K)
    (b : iter (readStep P.funcs) copies.length (K, copies) = some s) (c : (⟨s.1.funcs, s.1.data⟩ : Edge.Program) = r) : P.program vars copies = r := by
  have : P.read vars copies = .ok s.1 := by
    unfold Package.read
    generalize List.foldlM (m := Except String) _ _ vars = x at a
    cases x <;> cases a
    exact iter_read b
  rw [Package.program, this]; exact c

open Lean Meta in
/-- A list, with its items or their first parts evaluated. -/
partial def listed (e : Lean.Expr) : MetaM Lean.Expr := do
  let whnf (e : Lean.Expr) : MetaM Lean.Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  let e ← whnf e
  let (``List.cons, #[t, a, r]) := e.getAppFnArgs | return e
  let a ← whnf a
  let a ← if let (``Prod.mk, #[α, β, x, y]) := a.getAppFnArgs then pure (mkApp4 a.getAppFn α β (← whnf x) y) else pure a
  return mkApp3 e.getAppFn t a (← listed r)

open Lean Meta in
/-- Two lists are the same for the kernel. -/
elab "kernel_same" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "an equation is expected"
  let same (x y : Lean.Expr) := do mkExpectedTypeHint (← mkEqRefl x) (← mkEq x y)
  let (x, y) := (← listed a, ← listed b)
  let t ← inferType a
  let trans (x y z p q : Lean.Expr) := mkApp6 (mkConst ``Eq.trans [1]) t x y z p q
  g.assign (trans a x b (← same a x) (trans x y b (← same x y) (← same y b)))

theorem fold_congr {α β σ} {f g : α → β} {step : σ → β → Except String σ} : ∀ {l k : List α} {s}, l.map f = k.map g →
    l.foldlM (fun s a => step s (f a)) s = k.foldlM (fun s a => step s (g a)) s := fun {l k s} h => by
  rw [← List.foldlM_map, h, List.foldlM_map]

/-- Packages that agree in what is read. -/
theorem program_congr {P Q : Package} {v w c d} (a : v.map (P.vars[·]?) = w.map (Q.vars[·]?))
    (b : c.map (fun c : Copy => (P.funcs[c.func]?, c.static, c.fixed)) = d.map fun c : Copy => (Q.funcs[c.func]?, c.static, c.fixed)) :
    P.program v c = Q.program w d := by
  have : P.read v c = Q.read w d := by
    unfold Package.read
    rw [fold_congr (step := fun K (x : Option _) => x.elim (throw "variable") (global K)) a]
    congr 1; funext K
    exact fold_congr (step := fun K (x : Option Decl × _ × _) => x.1.elim (throw "function") (function K · x.2.1 x.2.2)) b
  rw [Package.program, this]; rfl

/-! The parser is evaluated as it stands. -/
def readStep.k := readStep
theorem readStep.k_eq : readStep.k = readStep := rfl
def global.k := global
theorem global.k_eq : global.k = global := rfl

end NistP.GoSmall.Words
