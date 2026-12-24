import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Split
/-! Sums of oracles: one table splits into independent tables, and any summand can be simulated
inside the program. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp
variable {Q Q' Q₁ Q₂ Q₃ : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
  {R₃ : Q₃ → Type} {α σ τ σ₁ σ₂ σ₃ : Type}

theorem run_subst_ask (f : Q' → Q) (h : ∀ q, σ → PMF (R q × σ))
    (c : Comp Q' (fun q => R (f q)) α) (s : σ) :
    (c.subst fun q => ask (f q)).run h s = c.run (fun q => h (f q)) s := by
  rw [run_subst]; simp

theorem run_liftL (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α)
    (s : σ) (t : τ) :
    (liftL c).run (prodH h h') (s, t) = (c.run h s).map fun o => (o.1, o.2, t) := by
  rw [run_map_state' (h' := fun q => prodH h h' (.inl q)) (fun s => (s, t)) (fun _ _ => rfl)]
  exact run_subst_ask (R := SumR R R') Sum.inl _ c _

theorem run_liftR (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q' R' α)
    (s : σ) (t : τ) :
    (liftR c).run (prodH h h') (s, t) = (c.run h' t).map fun o => (o.1, s, o.2) := by
  rw [run_map_state' (h' := fun q => prodH h h' (.inr q)) (fun t => (s, t)) (fun _ _ => rfl)]
  exact run_subst_ask (R := SumR R R') Sum.inr _ c _

theorem Comp.Cost.liftR {w : Q ⊕ Q' → ℕ} {c : Comp Q' R' α} {n : ℕ}
    (h : c.Cost (fun q => w (.inr q)) n) : Cost (R := SumR R R') w (liftR c) n :=
  Cost.subst (fun q => Cost.ask (R := SumR R R') (.inr q)) h

theorem cost_keepL (h' : ∀ q, τ → PMF (R' q × τ)) {w : Q ⊕ Q' → ℕ}
    {c : Comp (Q ⊕ Q') (SumR R R') α} {n : ℕ} (hc : c.Cost w n) (t : τ) :
    (c.sim (keepL h') t).Cost (fun q => w (.inl q)) n :=
  hc.sim (by rintro (q | q) t; exacts [(Cost.ask q).map _, Cost.coin _ _]) t

theorem cost_keepR (h : ∀ q, σ → PMF (R q × σ)) {w : Q ⊕ Q' → ℕ}
    {c : Comp (Q ⊕ Q') (SumR R R') α} {n : ℕ} (hc : c.Cost w n) (s : σ) :
    (c.sim (keepR h) s).Cost (fun q => w (.inr q)) n :=
  hc.sim (by rintro (q | q) t; exacts [Cost.coin _ _, (Cost.ask q).map _]) s

theorem sim_keepL_liftL (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (t : τ) :
    (liftL c).sim (keepL h') t = (fun a => (a, t)) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

variable [DecidableEq Q] [DecidableEq Q']

omit [DecidableEq Q] [DecidableEq Q'] in
/-- A map of the right-hand state under `prodH`. -/
theorem run_prodH_map_right {τ' : Type} (h : ∀ q, σ → PMF (R q × σ))
    {g : ∀ q, τ → PMF (R' q × τ)} {g' : ∀ q, τ' → PMF (R' q × τ')} (f : τ → τ')
    (step : ∀ q t, (g q t).map (fun o => (o.1, f o.2)) = g' q (f t))
    (c : Comp (Q ⊕ Q') (SumR R R') α) (s : σ) (t : τ) :
    (c.run (prodH h g) (s, t)).map (fun o => (o.1, o.2.1, f o.2.2)) =
      c.run (prodH h g') (s, f t) := by
  refine run_map_state' (fun x : σ × τ => (x.1, f x.2)) ?_ c (s, t)
  rintro (q | q) ⟨s, t⟩
  · simp [prodH, PMF.map_comp, Function.comp_def]
  · simp [prodH, ← step, PMF.map_comp, Function.comp_def]

/-- One lazy oracle on a sum of three. -/
theorem run_ro_split₃ [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃]
    (D : ∀ q : Q₁ ⊕ Q₂ ⊕ Q₃, PMF (SumR R₁ (SumR R₂ R₃) q))
    (c : Comp (Q₁ ⊕ Q₂ ⊕ Q₃) (SumR R₁ (SumR R₂ R₃)) α) (L : Log _ _) :
    (c.run (ro D) L).map (fun o => (o.1, o.2.left, o.2.right.left, o.2.right.right)) =
      c.run (prodH (ro fun q => D (.inl q))
        (prodH (ro fun q => D (.inr (.inl q))) (ro fun q => D (.inr (.inr q)))))
        (L.left, L.right.left, L.right.right) := by
  rw [← run_prodH_map_right (g := ro fun q => D (.inr q)) _ (fun L => (L.left, L.right)) _ c,
    ← run_ro_split, PMF.map_comp]; · rfl
  intro q L
  simpa using run_ro_split (fun q => D (.inr q)) (ask q) L

end Sylvanite
