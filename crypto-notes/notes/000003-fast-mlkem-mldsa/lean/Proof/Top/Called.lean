import Proof.Top.Command
import Proof.Top.Backs
/-! # Which of the C functions of `TCB/Standins.lean` a translation unit calls -/
namespace PQ.Top
open NistP.Edge Lean Elab Command Meta

deriving instance DecidableEq for Kind

def fns : Code → List String → List String
  | .fn g, l => g :: l
  | .set _ a, l | .cast _ _ a, l | .load _ a, l | .alloca a, l | .ret a, l => fns a l
  | .bin _ _ a b, l | .step _ _ a b, l | .narrow a b, l | .store _ a b, l | .scope _ a _ b, l | .seq a b, l | .loop a b, l | .call a b, l
  | .arg a b, l => fns a (fns b l)
  | .copy _ a b c, l | .fill a b c, l | .ite a b c, l => fns a (fns b (fns c l))
  | .apart a b c d, l => fns a (fns b (fns c (fns d l)))
  | _, l => l

theorem mem_fns {f : String} (c : Code) : ∀ l, names f c = true ∨ f ∈ l → f ∈ fns c l := by
  induction c <;> intro l h <;> simp only [names, fns, Bool.or_eq_true, beq_iff_eq, List.mem_cons, Bool.false_eq_true, false_or, or_assoc] at h ⊢
  any_goals exact h
  all_goals grind

def allFns (l : List (String × Func)) : List String := l.foldr (fun e => fns e.2.body) []

def among (known : List String) : List (String × Kind) := kinds.filter fun e => (known.map code).contains (code e.1)

theorem named_known {P : Program} {known : List String} {idx : List Nat} (h : allFns P.funcs = idx.map (("" :: known).getD · ""))
    {F f} (hF : F ∈ P.funcs) (a : names f F.2.body = true) : f ∈ "" :: known := by
  have : ∀ l : List (String × Func), F ∈ l → f ∈ allFns l := by
    intro l; induction l with
    | nil => nofun
    | cons x r ih => exact fun m => mem_fns _ _ ((List.mem_cons.1 m).imp (fun c : F = x => c ▸ a) ih)
  obtain ⟨i, _, hi⟩ := List.mem_map.1 (h ▸ this _ hF)
  rw [← hi, List.getD_eq_getElem?_getD]
  cases c : ("" :: known)[i]? with
  | none => exact List.mem_cons_self ..
  | some x => exact List.mem_of_getElem? c

theorem called_among {P : Program} {known : List String} {idx : List Nat} (h : allFns P.funcs = idx.map (("" :: known).getD · "")) :
    ∀ e ∈ called P, e ∈ among ("" :: known) := fun e he => by
  obtain ⟨k, a⟩ := List.mem_filter.1 he
  obtain ⟨F, hF, a⟩ := List.any_eq_true.1 a
  exact List.mem_filter.2 ⟨k, List.contains_iff_mem.2 (List.mem_map.2 ⟨e.1, named_known h hF a, rfl⟩)⟩

/-- Defines `N.known` and proves `N.sub : ∀ e ∈ called P, e ∈ among ("" :: N.known)`. -/
elab "c_called " N:ident P:ident : command => do
  let p ← liftTermElabM (realizeGlobalConstNoOverload P)
  let n := (← getCurrNamespace) ++ N.getId
  liftTermElabM <| deep do
    let v ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
    let all := allFns v.funcs
    let known := all.eraseDups
    let (k, i) ← Isa.Kernel.M.run do
      pure (← Isa.Kernel.addPlain (n ++ `known) (toTypeExpr (List String)) (toExpr known),
        ← unsafe define (n ++ `idx) (toTypeExpr (List Nat)) (unsafeCast (all.map (known.idxOf · + 1))))
    let rhs ← Term.elabTerm (← `(List.map (("" :: $(← Term.exprToSyntax k)).getD · "") $(← Term.exprToSyntax i))) none
    byKernel (n ++ `all) (mkApp (mkConst ``allFns) (mkApp (mkConst ``Program.funcs) (mkConst p))) (← instantiateMVars rhs)
  elabCommand (← `(theorem $(mkIdent (N.getId ++ `sub)) : ∀ e ∈ called $P, e ∈ among ("" :: $(mkIdent (N.getId ++ `known))) :=
    called_among $(mkIdent (N.getId ++ `all))))

end PQ.Top
