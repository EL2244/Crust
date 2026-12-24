import Sylvanite.Spec.Math.Quantum.Split
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Closure
/-!
`fixL'` answers left queries from a fixed function; `serveStep` is `Model.serve` on quantum programs. Facts relate
their simulation and substitution to evaluation.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final
variable {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  {α σ : Type}

/-- Answers the left queries from `H₁`. -/
def fixL' (H₁ : ∀ q, R₁ q) : ∀ q : Q₁ ⊕ Q₂, Comp Q₂ R₂ (SumR R₁ R₂ q)
  | .inl q => .pure (H₁ q)
  | .inr q => ask q

theorem eval_fixL' (H₁ : ∀ q, R₁ q) (H₂ : ∀ q, R₂ q) (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) :
    (c.subst (fixL' H₁)).eval H₂ = c.eval (joinH H₁ H₂) :=
  eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c

variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

theorem eval_keepL (H₁ : ∀ q, R₁ q) (c : Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) (L : Log Q₂ R₂) :
    (c.sim (keepL (ro (unif R₂))) L).eval H₁ = (c.subst (fixL' H₁)).run (ro (unif R₂)) L := by
  rw [eval_sim, run_subst]
  congr 1
  funext q L
  rcases q with q | q <;> simp [keepL, fixL', PMF.pure_map]

namespace Local
variable {M : Reg Q}
variable [DecidableEq Q] [∀ q, Nonempty (R q)]
/-- The run on a function, with the challenger's state. -/
noncomputable def both {M : Reg Q} (H : ∀ q, R q) (h : ∀ g, σ → PMF (RG g × σ)) :
    ∀ x : (Op R M ⊕ Q) ⊕ G, Ket M.W × σ → PMF (SumR (SumR OpR R) RG x × (Ket M.W × σ))
  | .inl (.inl o), s => (opAt H o s.1).map fun r => (r.1, r.2, s.2)
  | .inl (.inr q), s => PMF.pure (H q, s)
  | .inr g, s => (h g s.2).map fun o => (o.1, s.1, o.2)

end Local

/-- `Model.serve` on quantum programs. -/
def serveStep {M : Reg Q} (h : ∀ g, σ → Comp Q R (RG g × σ)) :
    ∀ x : (Op R M ⊕ Q) ⊕ G, σ → Prog R M Q R (SumR (SumR OpR R) RG x × σ)
  | .inl x, s => (·, s) <$> ask x
  | .inr g, s => liftR (h g s)

omit [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] in
theorem run_stepAt_liftR {Y : Type} {RY : Y → Type} {M : Reg Q} {τ : Type} (H : τ → ∀ q, R q)
    (h : ∀ y, τ → PMF (RY y × τ)) (c : Comp Y RY α) (ψ : Ket M.W) (t : τ) :
    (liftR c : Prog R M Y RY α).run (stepAt H h) (ψ, t) =
      (c.run h t).map fun o => (o.1, ψ, o.2) := by
  induction c generalizing t with
  | pure a => simp [liftR, PMF.pure_map]
  | query q k ih => simp [liftR, stepAt, PMF.map_bind, PMF.bind_map, Function.comp_def] at ih ⊢; simp [ih]
  | sample p k ih => simp [liftR, PMF.map_bind] at ih ⊢; simp [ih]

omit [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] in
theorem evalAt_serve {M : Reg Q} (H : ∀ q, R q) (h : ∀ g, σ → Comp Q R (RG g × σ))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (s : σ) :
    evalAt (A.sim (serveStep h) s) H =
      (A.run (Local.both H fun g s => (h g s).eval H) (M.init, s)).map fun o => (o.1, o.2.2) := by
  rw [evalAt, run_sim, PMF.map_comp, ← run_map_state' (fun s : σ × Ket M.W × Unit => (s.2.1, s.1))
    (h := compose (serveStep h) _) _ A (s, M.init, ()), PMF.map_comp]
  · rfl
  rintro ((o | q) | g) ⟨s, ψ, u⟩ <;>
    simp [compose, serveStep, stepAt, Local.both, PMF.map_comp, Function.comp_def, PMF.pure_map,
      run_stepAt_liftR, eval_eq_run]

namespace Local
variable {M : Reg Q} [DecidableEq Q] [∀ q, Nonempty (R q)]
variable [∀ q, Fintype (R q)]
theorem sim_serve_liftL (h : ∀ g, σ → Comp Q R (RG g × σ)) (c : Prog R M Q R α) (s : σ) :
    (liftL c).sim (serveStep h) s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => simp [liftL, serveStep, map_def, ask] at ih ⊢; simp [ih]
  | sample p k ih => simp [liftL, map_def] at ih ⊢; simp [ih]

theorem den_map {Y : Type} {RY : Y → Type} {β : Type} (hash : ∀ q, Comp Y RY (R q)) (f : α → β)
    (c : Prog R M Y RY α) : den hash (f <$> c) = f <$> den hash c := by
  simp [den]

end Local
end Sylvanite.Quantum
