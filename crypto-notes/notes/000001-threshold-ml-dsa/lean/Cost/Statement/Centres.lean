import Cost.Statement.Ladder
/-! # Added noise with a distribution of its own at each coefficient

The distributions are fixed before the reduction runs, so the program holds one table for each of the 2,816 coefficients.
Its length grows by that factor, and its running time does not. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder

/-- **Noise at each place.** The form of `Noise` with one distribution, and one table, for each coefficient. -/
def NoiseAt : Prop := ∀ (ν₁ : Fin (5 * 256) → PMF ℤ) (ν₂ : Fin (6 * 256) → PMF ℤ) (B k : ℕ), B < q →
  ∃ M : Reduction, M.size ≤ 2 ^ 20 + 2816 * ((2 * B + 1) * (k + 3)) ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ D : W.Distinguisher (Vec 6 Fq),
    O.Runs Instance Prop M (joined D) (2 ^ 29 + 2816 * ((2 * B + 1) * (3 * k + 120))) ∧ ∀ χ,
    |W.mlwe (conv χ (indep₂ ν₁ ν₂)) D - W.mlwe χ fun a t => O.run Prop M (joined D) (a, t)| ≤
      ∑ i, tail (ν₁ i) B + ∑ i, tail (ν₂ i) B + 2816 * (2 * B) / 2 ^ k
/-- **Wide Gaussians around fixed centres.** The form of `Gaussians` with a centre in `[-1, 1]` for each coefficient. The
program depends on the centres and holds their tables, so it is `2^10` times as long. -/
def GaussiansAt : Prop := ∀ (a₁ a₂ : ℝ) (a : ℕ) (u : Vec 5 ℝ × Vec 6 ℝ), 21 ≤ a₁ → 21 ≤ a₂ → a₁ ≤ a → a₂ ≤ a → a < 2 ^ 18 →
  (∀ i, |u.1 i| ≤ 1) → (∀ i, |u.2 i| ≤ 1) → ∃ M : Reduction, M.size ≤ 2 ^ 24 * a ∧
  ∀ (O : Oracles) env matrix, let W := O.world env matrix; ∀ D : W.Distinguisher (Vec 6 Fq),
    O.Runs Instance Prop M (joined D) (2 ^ 29 + 2 ^ 27 * a) ∧
    |W.mlwe (gaussAt a₁ a₂ u) D - W.mlwe65 fun a t => O.run Prop M (joined D) (a, t)| ≤ 1 / 2 ^ 142
end Cost.Ladder
