import Gyre.Party.Many.Quantum.Proof.Top
import Gyre.Party.Many.Quantum.Proof.Sized
/-! # The whole bound in numbers -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Quantum
open scoped BigOperators
open Gyre.Engine (Setup)

theorem sum_mean {ι γ : Type} [Fintype γ] [Nonempty γ] (s : Finset ι) (f : γ → ι → ℝ) {c : ℝ} (h : ∀ i, (𝔼 g, f g i) ≤ c) :
    (𝔼 g, ∑ i ∈ s, f g i) ≤ #s * c := by
  rw [expect_sum_comm, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => h i
theorem total_of (hH : Records.Typed.Lifted.Hides) (hR : Records.Typed.Lifted.ByRules) (hW : Band.Records.Lifted.ByRules) (hA : AgainstQuantum) : Total := by
  intro wide p κ K H E Ends dec A NG N L a F G q d h s c e m μ pre co caps hs π W 𝒯 C win rest s₀ c₀ hi hc
  have pos := expect_nonneg (s := univ) fun g _ => (each_table hH hR hW (H := H) (E := E) (Ends := Ends) (NG := NG) (N := N) pre
    (by unfold collided collisionBound; positivity) (by positivity) (by positivity) (by unfold chains chainBound; positivity) (meets_shadow κ K A caps hs).1 g).2
  have main := sized p κ K H E win wide Ends A.shadow NG N L a F G q d h co pos (hA wide p κ K H E Ends dec A NG N L a F G q d h pre caps hs)
  have f₀ : 0 ≤ π.failure := ENNReal.toReal_nonneg
  have links : max (𝔼 g, linkTerms κ K H E wide (𝒯 g) NG N) 0 ≤ p.N * s + 2 * p.T * K * (c + π.failure) := max_le (by
    have l₁ := (sum_mean p.Cᶜ _ hi).trans (mul_le_mul_of_nonneg_right (show (#p.Cᶜ : ℝ) ≤ p.N by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)) s₀)
    have l₂ := sum_mean (univ : Finset (Records.Tag p.T × Fin K)) _ fun y => hc y.1 y.2
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at l₂
    push_cast at l₂
    simp only [linkTerms, Records.linkTerms, expect_add_distrib, Fintype.expect_const]
    refine (add_le_add (add_le_add l₁ l₂) le_rfl).trans_eq ?_
    show _ + 2 * (p.T : ℝ) * K * π.failure = _
    ring) (by positivity)
  have done {k : ℝ} (u : (𝔼 g, keyTerms κ K H E wide (𝒯 g) NG N L) ≤ k) : win ≤ rest + 4 * k := by unfold rest; linarith
  cases wide
  · refine fun he hm hμ => (done (k := NG * (e + N * (m + μ + 1 / 2 ^ 299))) ?_).trans_eq (by ring)
    have one := sum_mean (range NG) _ (c := e + N * m) fun j => (expect_add_distrib ..).trans_le (add_le_add (he j) ((sum_mean (range N) _ (hm j)).trans_eq
      (by rw [card_range])))
    have two := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg N)) (Nat.cast_nonneg NG)
    rw [card_range] at one
    simp only [keyTerms, Bool.false_eq_true, if_false, expect_add_distrib, Fintype.expect_const]
    rw [div_eq_mul_one_div (N : ℝ)]
    generalize (1 : ℝ) / 2 ^ 299 = u
    linarith
  · refine fun he hμ => (done (k := NG * (e + μ + N / 2 ^ 299)) ?_).trans_eq (by ring)
    have one := sum_mean (range NG) _ he
    have two := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg NG)
    rw [card_range] at one
    simp only [keyTerms, if_true, expect_add_distrib, Fintype.expect_const]
    generalize (N : ℝ) / 2 ^ 299 = u
    linarith
end Gyre.Party.Many.Lifted
