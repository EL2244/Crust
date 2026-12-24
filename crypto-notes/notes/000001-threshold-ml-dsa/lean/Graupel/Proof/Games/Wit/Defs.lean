import Common.Tools.Mean
open Common

noncomputable section
namespace Graupel.Proof.Games.Wit
open Classical Finset
open scoped ENNReal

abbrev prob {α : Type} (p : PMF α) (E : α → Prop) : ℝ≥0∞ := mean p fun a => ind (E a)
def Sub {α : Type} (p : PMF α) (X : α → ℝ) (K v : ℝ) : Prop :=
  ∀ l : ℝ, mean p (fun a => .ofReal (Real.exp (l * X a))) ≤ .ofReal (K * Real.exp (l ^ 2 * v / 2))

end Graupel.Proof.Games.Wit
