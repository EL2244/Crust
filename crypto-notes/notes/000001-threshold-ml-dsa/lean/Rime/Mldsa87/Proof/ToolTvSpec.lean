import Common.Laws
noncomputable section
namespace Rime
open Common
open scoped ENNReal
def tv {β : Type} (p q : PMF β) : ℝ≥0∞ := ∑' a, (p a - q a)
def Varies : Prop := (∀ (β γ : Type) (p q r : PMF β),
    tv p q = (⨆ S : Set β, p.toOuterMeasure S - q.toOuterMeasure S) ∧ tv p q = tv q p ∧ tv p r ≤ tv p q + tv q r ∧
    (∀ F : β → ℝ≥0∞, (∀ a, F a ≤ 1) → avg p F ≤ avg q F + tv p q) ∧
    (∀ K K' : β → PMF γ, tv (p.bind K) (q.bind K') ≤ tv p q + avg p fun a => tv (K a) (K' a)) ∧
    ∀ c : ℝ≥0∞, (∀ a, c * q a ≤ p a) → tv p q ≤ 1 - c) ∧
  ∀ (n : ℕ) (β : Type) (P P' : Fin n → PMF β), tv (each n P) (each n P') ≤ ∑ i, tv (P i) (P' i)
end Rime
