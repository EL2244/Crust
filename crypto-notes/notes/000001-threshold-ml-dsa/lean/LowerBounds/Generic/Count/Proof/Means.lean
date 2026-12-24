import LowerBounds.Generic.Count.Statement
import LowerBounds.Exact.Proof.Law
import Common.Tools.Prog
import Common.Tools.Calls
import Common.Tools.Mean
/-! # Means over programs with no calls, and the exact hybrid over calls -/
noncomputable section
namespace LowerBounds.Generic.Count
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {α β σ₁ σ₂ Q : Type} {R : Q → Type} {n : ℕ}

/-- The mean of `g` over the result of `p`. -/
def ev (p : Game α) (g : α → ℝ≥0∞) : ℝ≥0∞ := mean (LowerBounds.Exact.law p) g

theorem ev_pure (a : α) (g : α → ℝ≥0∞) : ev (pure a) g = g a := by
  rw [ev, LowerBounds.Exact.law_pure, mean_pure]
theorem ev_bind (p : Game α) (f : α → Game β) (g : β → ℝ≥0∞) : ev (p >>= f) g = ev p fun a => ev (f a) g := by
  rw [ev, LowerBounds.Exact.law_bind, mean_bind]; rfl
theorem ev_map (f : α → β) (p : Game α) (g : β → ℝ≥0∞) : ev (f <$> p) g = ev p fun a => g (f a) := by
  rw [ev, LowerBounds.Exact.law_map, mean_map]; rfl
theorem ev_sample (q : PMF α) (g : α → ℝ≥0∞) : ev (sample q) g = mean q g := by
  rw [ev, LowerBounds.Exact.law_sample]
theorem ev_mono (p : Game α) {g g' : α → ℝ≥0∞} (h : ∀ a, g a ≤ g' a) : ev p g ≤ ev p g' :=
  mean_mono _ fun a _ => h a
theorem ev_le_one (p : Game α) {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) : ev p g ≤ 1 := mean_le_one _ h
theorem ev_sum {ι : Type} (s : Finset ι) (p : Game α) (g : ι → α → ℝ≥0∞) :
    ev p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, ev p (g i) := mean_sum s _ g
theorem Pr_eq (p : Game Prop) : Env.closed.Pr p = (ev p ind).toReal := by
  rw [ev, mean_ind_true]; rfl

theorem law_each (f : Fin n → Game α) :
    LowerBounds.Exact.law (each n f) = each n fun i => LowerBounds.Exact.law (f i) := by
  induction n with
  | zero => exact LowerBounds.Exact.law_pure _
  | succ n ih =>
    rw [each_succ, each_succ, LowerBounds.Exact.law_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [LowerBounds.Exact.law_bind, ih]
    exact congrArg _ (funext fun v => LowerBounds.Exact.law_pure _)

/-- One of several independent runs may be made anew, first. -/
theorem ev_each_update (f : Fin n → Game α) (i : Fin n) (g : (Fin n → α) → ℝ≥0∞) :
    ev (each n f) g = ev (f i) fun a => ev (each n f) fun v => g (update v i a) := by
  simp only [ev, law_each]
  exact mean_each_update _ i g
/-- One result of several independent runs has the distribution of its own run. -/
theorem ev_each_apply (f : Fin n → Game α) (i : Fin n) (g : α → ℝ≥0∞) :
    ev (each n f) (fun v => g (v i)) = ev (f i) g := by
  rw [ev_each_update f i]
  simp only [update_self, ev, mean_const]

/-- If each call keeps a relation between the states of two hosts and gives the same answers, so does a whole run. -/
theorem serve_rel (h₁ : (x : Q) → σ₁ → Game (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Game (R x × σ₂)) (Rel : σ₁ → σ₂ → Prop)
    (step : ∀ x s₁ s₂, Rel s₁ s₂ → ∀ (G₁ : R x × σ₁ → ℝ≥0∞) (G₂ : R x × σ₂ → ℝ≥0∞),
      (∀ r t₁ t₂, Rel t₁ t₂ → G₁ (r, t₁) ≤ G₂ (r, t₂)) → ev (h₁ x s₁) G₁ ≤ ev (h₂ x s₂) G₂)
    (p : Prog Q R α) (G₁ : α × σ₁ → ℝ≥0∞) (G₂ : α × σ₂ → ℝ≥0∞)
    (hG : ∀ a t₁ t₂, Rel t₁ t₂ → G₁ (a, t₁) ≤ G₂ (a, t₂)) :
    ∀ s₁ s₂, Rel s₁ s₂ → ev (p.serve h₁ s₁) G₁ ≤ ev (p.serve h₂ s₂) G₂ := by
  induction p with
  | ret a =>
    intro s₁ s₂ hs
    exact (ev_pure (a, s₁) G₁).trans_le ((hG a s₁ s₂ hs).trans_eq (ev_pure (a, s₂) G₂).symm)
  | draw q k ih =>
    intro s₁ s₂ hs
    show ev (sample q >>= fun b => (k b).serve h₁ s₁) G₁ ≤ ev (sample q >>= fun b => (k b).serve h₂ s₂) G₂
    rw [ev_bind, ev_bind]
    exact ev_mono _ fun b => ih b s₁ s₂ hs
  | ask x k ih =>
    intro s₁ s₂ hs
    show ev (h₁ x s₁ >>= fun r => (k r.1).serve h₁ r.2) G₁ ≤ ev (h₂ x s₂ >>= fun r => (k r.1).serve h₂ r.2) G₂
    rw [ev_bind, ev_bind]
    exact step x s₁ s₂ hs _ _ fun r t₁ t₂ ht => ih r t₁ t₂ ht

theorem serve_none {σ : Type} (p : Game α) (h : (x : Empty) → σ → Game (Unit × σ)) (s : σ) :
    p.serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim

end LowerBounds.Generic.Count
