import Sylvanite.Spec.Math.Oracle.Split
/-!
Oracle computations on a sum of query types: `Cost` carries over through `liftL`, `keepL`/`keepR` simulation matches
the product handler, and a lazy oracle on a sum splits in two.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type}
theorem Comp.Cost.liftL {w : Q ⊕ Q' → ℕ} {c : Comp Q R α} {n : ℕ}
    (h : c.Cost (fun q => w (.inl q)) n) : Cost (R := SumR R R') w (liftL c) n :=
  Cost.subst (fun q => Cost.ask (R := SumR R R') (.inl q)) h
theorem run_keepL (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ))
    (c : Comp (Q ⊕ Q') (SumR R R') α) (s : σ) (t : τ) :
    (c.sim (keepL h') t).run h s =
      (c.run (prodH h h') (s, t)).map fun o => ((o.1, o.2.2), o.2.1) := by
  rw [run_sim, ← run_map_state' (h := prodH h h') (h' := compose (keepL h') h)
    (fun x => (x.2, x.1)) _ c (s, t),
    PMF.map_comp]; · rfl
  rintro (q | q) ⟨s, t⟩ <;> simp [prodH, compose, keepL, PMF.map_comp, Function.comp_def]

theorem run_keepR (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ))
    (c : Comp (Q ⊕ Q') (SumR R R') α) (s : σ) (t : τ) :
    (c.sim (keepR h) s).run h' t =
      (c.run (prodH h h') (s, t)).map fun o => ((o.1, o.2.1), o.2.2) := by
  rw [run_sim]; congr 2; funext q ⟨s, t⟩
  rcases q with q | q <;> simp [prodH, compose, keepR, PMF.map_comp, Function.comp_def]

variable [DecidableEq Q] [DecidableEq Q']

/-- One lazy oracle on a sum is two independent lazy oracles. -/
theorem run_ro_split (D : ∀ q : Q ⊕ Q', PMF (SumR R R' q)) (c : Comp (Q ⊕ Q') (SumR R R') α)
    (L : Log (Q ⊕ Q') (SumR R R')) :
    (c.run (ro D) L).map (fun o => (o.1, o.2.left, o.2.right)) =
      c.run (prodH (ro fun q => D (.inl q)) (ro fun q => D (.inr q))) (L.left, L.right) := by
  refine run_map_state' (fun L => (L.left, L.right)) ?_ c L
  rintro (q | q) L
  · cases h : L.get (.inl q) with
    | some r =>
      rw [ro_of_some D h, prodH, ro_of_some _ ((L.get_left q).trans h), PMF.pure_map, PMF.pure_map]
    | none =>
      rw [ro_of_none D h, prodH, ro_of_none _ ((L.get_left q).trans h), PMF.map_comp, PMF.map_comp]
      rfl
  · cases h : L.get (.inr q) with
    | some r =>
      rw [ro_of_some D h, prodH, ro_of_some _ ((L.get_right q).trans h), PMF.pure_map, PMF.pure_map]
    | none =>
      rw [ro_of_none D h, prodH, ro_of_none _ ((L.get_right q).trans h), PMF.map_comp, PMF.map_comp]
      rfl

end Sylvanite
