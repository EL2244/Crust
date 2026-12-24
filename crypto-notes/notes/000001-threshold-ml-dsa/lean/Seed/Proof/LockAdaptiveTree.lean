import Common.Tools.Law
/-! # Two hosts that answer alike until a state from which nothing is paid -/
noncomputable section
namespace Seed.Tree
open Classical Common
open scoped ENNReal
variable {Q α A B : Type} {R : Q → Type}

theorem mean_dead {h : (x : Q) → A → PMF (R x × A)} {D : A → Prop} {φ : α × A → ℝ≥0∞}
    (keep : ∀ x a, D a → ∀ r ∈ (h x a).support, D r.2) (zero : ∀ r, D r.2 → φ r = 0) (p : Prog Q R α) {a : A}
    (ha : D a) : Common.mean (lawWith h p a) φ = 0 :=
  (mean_congr _ fun r hr => zero r (lawWith_inv keep p ha r hr)).trans (mean_const _ 0)

/-- Related states get one answer and stay related, or both hosts move to dead states, which stay dead and pay nothing.
Then a program earns the same mean pay under both hosts. -/
theorem mean_until {h₁ : (x : Q) → A → PMF (R x × A)} {h₂ : (x : Q) → B → PMF (R x × B)} {Rel : A → B → Prop}
    {D₁ : A → Prop} {D₂ : B → Prop} {φ₁ : α × A → ℝ≥0∞} {φ₂ : α × B → ℝ≥0∞}
    (keep₁ : ∀ x a, D₁ a → ∀ r ∈ (h₁ x a).support, D₁ r.2) (keep₂ : ∀ x b, D₂ b → ∀ r ∈ (h₂ x b).support, D₂ r.2)
    (zero₁ : ∀ r, D₁ r.2 → φ₁ r = 0) (zero₂ : ∀ r, D₂ r.2 → φ₂ r = 0)
    (pay : ∀ y a b, Rel a b → φ₁ (y, a) = φ₂ (y, b))
    (hstep : ∀ x a b, Rel a b → ((∀ r ∈ (h₁ x a).support, D₁ r.2) ∧ ∀ r ∈ (h₂ x b).support, D₂ r.2) ∨
      ∃ r a' b', h₁ x a = .pure (r, a') ∧ h₂ x b = .pure (r, b') ∧ Rel a' b')
    (p : Prog Q R α) (a : A) (b : B) (h : Rel a b ∨ (D₁ a ∧ D₂ b)) :
    Common.mean (lawWith h₁ p a) φ₁ = Common.mean (lawWith h₂ p b) φ₂ := by
  rcases h with h | h
  · induction p generalizing a b with
    | ret y => simp only [lawWith, mean_pure, pay y a b h]
    | draw q k ih => simp only [lawWith, mean_bind, ih _ a b h]
    | ask x k ih =>
      simp only [lawWith, mean_bind]
      rcases hstep x a b h with ⟨d₁, d₂⟩ | ⟨r, a', b', e₁, e₂, hr⟩
      · rw [mean_congr _ fun r hr => mean_dead keep₁ zero₁ (k r.1) (d₁ r hr),
          mean_congr _ fun r hr => mean_dead keep₂ zero₂ (k r.1) (d₂ r hr), mean_const, mean_const]
      · rw [e₁, e₂, mean_pure, mean_pure]
        exact ih r a' b' hr
  · rw [mean_dead keep₁ zero₁ p h.1, mean_dead keep₂ zero₂ p h.2]
end Seed.Tree
