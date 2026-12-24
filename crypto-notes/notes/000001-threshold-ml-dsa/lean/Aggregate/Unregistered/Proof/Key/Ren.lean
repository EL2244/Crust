import Aggregate.Unregistered.Statement.Key.SigDefs

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Ren

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem eval_renT (f : ℕ → ℕ) (z : ℕ → W) (t : Term) : (renT f t).eval z = t.eval (z ∘ f) := by
  cases t <;> rfl

theorem evalTerms_ren (f : ℕ → ℕ) (z : ℕ → W) : ∀ l : List Term, evalTerms z (l.map (renT f)) = evalTerms (z ∘ f) l
  | [] => rfl
  | t :: l => by rw [List.map_cons, evalTerms, evalTerms, eval_renT, evalTerms_ren f z l]

theorem eval_renE (f : ℕ → ℕ) (z : ℕ → W) (e : WordExpr) : (renE f e).eval z = e.eval (z ∘ f) := by
  simp only [renE, WordExpr.eval, evalTerms_ren]

theorem renG_ok (f : ℕ → ℕ) (z : ℕ → W) (g : GenRow) : (renG f g).Ok z ↔ g.Ok (z ∘ f) := by
  simp only [renG, GenRow.Ok, eval_renE]

theorem rows_ok (f : ℕ → ℕ) (z : ℕ → W) (l : List GenRow) : (∀ g ∈ l.map (renG f), g.Ok z) ↔ ∀ g ∈ l, g.Ok (z ∘ f) := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, renG_ok]

theorem renU_inp (g f : ℕ → ℕ) (z : ℕ → W) (u : Call) : (renU g f u).inp z = u.inp (z ∘ f) := by
  funext x y s
  simp only [Call.inp, renU, eval_renE]

theorem state_ren (tl tl' : ℕ) (f : ℕ → ℕ) (z : ℕ → W) (t t' : ℕ)
    (h : ∀ l < 25, f (l * 2 ^ tl + t) = l * 2 ^ tl' + t') : state tl' z t' = state tl (z ∘ f) t := by
  funext x y s
  have hx := x.isLt
  have hy := y.isLt
  simp only [state, Function.comp, h (x.val + 5 * y.val) (by omega)]

theorem renU_ok (tl tl' : ℕ) (g f : ℕ → ℕ) (z : ℕ → W) (u : Call)
    (h : ∀ r < u.rc.length, ∀ l < 25, f (l * 2 ^ tl + (u.t0 + r)) = l * 2 ^ tl' + (g u.t0 + r)) :
    (renU g f u).Ok tl' z ↔ u.Ok tl (z ∘ f) := by
  have hs : ∀ r < u.rc.length, state tl' z (g u.t0 + r) = state tl (z ∘ f) (u.t0 + r) :=
    fun r hr => state_ren tl tl' f z _ _ (h r hr)
  have hp : ∀ r < u.rc.length, (renU g f u).prev tl' z r = u.prev tl (z ∘ f) r := by
    intro r hr
    unfold Call.prev
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0, renU_inp]
    · rw [if_neg h0, if_neg h0]
      have := hs (r - 1) (by omega)
      rw [show g u.t0 + (r - 1) = (renU g f u).t0 + r - 1 by simp only [renU]; omega,
        show u.t0 + (r - 1) = u.t0 + r - 1 by omega] at this
      exact this
  constructor
  · intro hu r hr
    rw [← hs r hr, ← hp r hr]
    exact hu r hr
  · intro hu r hr
    have := hu r hr
    rw [← hs r hr, ← hp r hr] at this
    exact this

theorem units_ok (tl tl' : ℕ) (g f : ℕ → ℕ) (z : ℕ → W) (us : List Call)
    (h : ∀ u ∈ us, ∀ r < u.rc.length, ∀ l < 25, f (l * 2 ^ tl + (u.t0 + r)) = l * 2 ^ tl' + (g u.t0 + r)) :
    (∀ u ∈ us.map (renU g f), u.Ok tl' z) ↔ ∀ u ∈ us, u.Ok tl (z ∘ f) := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun H u hu => (renU_ok tl tl' g f z u (h u hu)).1 (H u hu),
    fun H u hu => (renU_ok tl tl' g f z u (h u hu)).2 (H u hu)⟩

theorem check_ren (c : CCirc) (tl' : ℕ) (g f : ℕ → ℕ) (z : ℕ → W)
    (h : ∀ u ∈ c.units, ∀ r < u.rc.length, ∀ l < 25, f (l * 2 ^ c.tl + (u.t0 + r)) = l * 2 ^ tl' + (g u.t0 + r)) :
    (⟨tl', c.units.map (renU g f), c.genRows.map (renG f)⟩ : CCirc).check z ↔ c.check (z ∘ f) := by
  unfold CCirc.check
  rw [← units_ok c.tl tl' g f z c.units h, ← rows_ok f z c.genRows]

end Aggregate.Circuit.Unregistered.Ren
