import Moulin.Proof.Signer.Whole.Base
open Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {O : Table}

theorem bind_true_le {α : Type} (p : PMF α) {f g : α → PMF Bool} (h : ∀ a, f a true ≤ g a true) :
    p.bind f true ≤ p.bind g true := by
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
theorem pure_true_le {a b : Bool} (h : a = true → b = true) : PMF.pure a true ≤ PMF.pure b true := by
  cases a
  · simp [PMF.pure_apply]
  · rw [h rfl]
theorem verdict_guess {o : Output} {l : List KeyState}
    (h : ∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2) : fixed O (verdict o l) true = 1 := by
  have e : fixed O (verdict o l) = PMF.pure true := by
    unfold verdict
    simp only [decide_eq_true h, Bool.or_true]
    split
    · split
      · simp only [fixed_bind, fixed_pure, PMF.bind_const]
      · simp only [fixed_bind, fixed_pure, PMF.bind_const]
    · simp only [fixed_bind, fixed_pure, PMF.bind_const]
  rw [e, PMF.pure_apply_self]

end Moulin.Proof.Up
