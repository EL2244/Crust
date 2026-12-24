import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
import Ml87.Glaze.Common.Ladder.Proof.Each
-- A copy of `Gyre.Links.Proof.ServiceKem`, cut to what is used here, with no constant changed.
/-! # Means over independent draws, entry by entry -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset Function
open scoped ENNReal BigOperators
variable {n : ℕ} {π : Primitives} (C : Finset (Fin n)) {α β γ : Type}

theorem mean_each_cons (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun a => mean (each n fun i => p i.succ) fun v => g (Fin.cons a v) := by
  rw [Ladder.each_succ', mean_bind]; simp only [mean_map]
end Gyre.Links
