import Ml87.Glaze.Rime.Mldsa87.Model.Functions
import Common.Hops.Game
import Ml87.Glaze.Rime.Model.Functions
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Defs
-- A copy of `Rime.Mldsa87.Proof.Figures.Spec`, cut to what is used here, with no constant changed.
/-! # The variances that the sampler takes -/
open Common Rime.Lemmas.GaussianHints Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Mldsa87
open Real Finset
open scoped ENNReal
namespace Constants
/-- The sampler takes these variances. -/
def Fits (v₁ v₂ : ℕ × ℕ) : Prop :=
  3057 + 28 * (ladder v₁.1 v₁.2).sum + 32 * (ladder v₂.1 v₂.2).sum ≤ 7616 ∧
  (0 < v₁.2 ∧ v₁.2 ≤ 4 * v₁.1 ∧ v₁.1 ≤ 496 * 4 ^ 12 * v₁.2) ∧ 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 10 * v₂.2
end Constants
open Rime.Mldsa87.Constants

end Rime.Mldsa87
