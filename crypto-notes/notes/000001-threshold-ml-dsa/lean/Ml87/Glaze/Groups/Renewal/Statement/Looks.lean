import Mathlib.Probability.Distributions.Gaussian.Real
/-! # A key on small groups, renewed: the split of a look

The first part of the proof of Lemma R3 in proofs/glaze-renewal.md. The error of a sample has the variance `ρ²`. The proof widens it to `ξ`, of variance `1/π₀`, and holds a *look* `ω`, which is `ξ` less an
independent normal value of precision `Π`. Each later generation takes a look `ω_e` of precision `π_e` out of it. Here `p` stands for a price `π`, and `P` for the precision `Π`.

**Beside that file.** The claims are identities of distributions. In `Chain` the prices of a generation may read `ξ` and all earlier looks, in all coefficients,
which is more than a game is shown. A normal value of variance `v` is
`√v` times a standard one. A generation that the budget does not bear shows nothing, which covers a game that is lost there. Coins of the game that are independent of these draws can be fixed first.
**Outside.** There is no sample, game or solver, so no claim says that these steps run without `ξ`. The rounding to the grid, the fraction of the sample, the step on orbits and the loss `Λ_emb` are not stated, and so Lemma R3
as a whole is not. That the copies of a later generation are independent of `ξ` and of other generations joins `Chain` and `Copies` given the past, and is not stated. The step from `Budget` to `Bears` is shown for
fixed prices only, by a witness. All draws are exact real numbers. -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open MeasureTheory ProbabilityTheory Finset Classical

/-- The normal distribution of mean 0 and variance `v`. -/
abbrev normal (v : ℝ) : Measure ℝ := gaussianReal 0 v.toNNReal

/-- **The first look.** Draw `ω` of variance `1/π₀ + 1/Π` and add `ρ² Π ω` to the error `e`. The new error `ξ` and the noise `ξ - ω` are independent, of variances `1/π₀` and `1/Π`. -/
def First : Prop := ∀ ρ p P : ℝ, 0 < ρ → 0 < p → 0 < P → P = 1 / ρ ^ 2 - p →
  ((normal (ρ ^ 2)).prod (normal (1 / p + 1 / P))).map (fun (e, ω) => (e + ρ ^ 2 * P * ω, e + ρ ^ 2 * P * ω - ω)) = (normal (1 / p)).prod (normal (1 / P))
/-- **One split.** Let `ν = ξ - ω` be the noise of the look, and draw `a` of variance `1/π - 1/Π`. The noises of `ω + a` and of `ω - a π/(Π - π)` are independent, of precisions `π` and `Π - π`. -/
def Split : Prop := ∀ p P : ℝ, 0 < p → p < P →
  ((normal (1 / P)).prod (normal (1 / p - 1 / P))).map (fun (ν, a) => (ν - a, ν + a * p / (P - p))) = (normal (1 / p)).prod (normal (1 / (P - p)))
/-- **The copies.** Let `π = ∑ β²/V`. For a noise `ν` of precision `π` and normal values `n_k` of variances `V_k`, the values `β ν + u` are independent normal values of variances `V_k`, for `u = n - β ⟨β, n⟩/π`. -/
def Copies : Prop := ∀ (κ : Type) [Fintype κ] (β V : κ → ℝ) (p : ℝ), (∀ k, 0 < V k) → 0 < p → p = ∑ k, β k ^ 2 / V k →
  ((normal (1 / p)).prod (Measure.pi fun k => normal (V k))).map (fun (ν, n) k => β k * ν + (n k - β k * (∑ l, β l * n l / V l) / p)) = Measure.pi fun k => normal (V k)

/-! ## All generations -/
variable {κ : Type} [Fintype κ]
/-- One standard normal value for each coefficient. -/
def normals (κ : Type) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1
/-- The error `ξ`, the looks `ω_e` that were handed out (0 elsewhere, and so `ω₀ = 0`), and the precision `Π` that is left. -/
abbrev Seen (κ : Type) := (κ → ℝ) × (ℕ → κ → ℝ) × (κ → ℝ)
/-- The budget bears the prices `p` in each coefficient. At `p = P`, or at `π₀ = 1/ρ²`, it is spent and the look is dropped, since no later price is borne. -/
def Bears (P p : κ → ℝ) : Prop := ∀ k, 0 < p k ∧ p k ≤ P k

variable (ρ p₀ : κ → ℝ) (price : ℕ → Seen κ → κ → ℝ)
/-- **The steps of the proof**, after `e` later generations, beside the look that is kept. The looks read `ω` and fresh draws, and `ξ` only through the price that the game names. -/
def reduced : ℕ → Measure (Seen κ × (κ → ℝ))
  | 0 => ((normals κ).prod (normals κ)).map fun (y, z) =>
      let P k := 1 / ρ k ^ 2 - p₀ k; let ω k := √(1 / p₀ k + 1 / P k) * z k
      ((fun k => ρ k * y k + ρ k ^ 2 * P k * ω k, 0, P), ω)
  | e + 1 => ((reduced e).prod (normals κ)).map fun (((ξ, looks, P), ω), z) =>
      let p := price e (ξ, looks, P); let a k := √(1 / p k - 1 / P k) * z k
      if Bears P p then ((ξ, Function.update looks (e + 1) (ω + a), P - p), fun k => ω k - a k * p k / (P k - p k)) else ((ξ, looks, P), ω)
/-- **Fresh looks**: `ξ` has the variance `1/π₀`, and each look is `ξ` less a new normal value of precision `π_e`. -/
def fresh : ℕ → Measure (Seen κ)
  | 0 => (normals κ).map fun y => (fun k => y k / √(p₀ k), 0, fun k => 1 / ρ k ^ 2 - p₀ k)
  | e + 1 => ((fresh e).prod (normals κ)).map fun ((ξ, looks, P), z) =>
      let p := price e (ξ, looks, P)
      if Bears P p then (ξ, Function.update looks (e + 1) fun k => ξ k - z k / √(p k), P - p) else (ξ, looks, P)

/-- **The chain.** Whatever prices the game names as it goes, the error and the looks that are handed out have the distribution of fresh looks. -/
def Chain : Prop := ∀ (κ : Type) [Fintype κ] (ρ p₀ : κ → ℝ) (price : ℕ → Seen κ → κ → ℝ), (∀ k, 0 < ρ k ∧ 0 < p₀ k ∧ p₀ k ≤ 1 / ρ k ^ 2) → (∀ e, Measurable (price e)) →
  ∀ e, (reduced ρ p₀ price e).map Prod.fst = fresh ρ p₀ price e ∧ IsProbabilityMeasure (fresh ρ p₀ price e)

end Glaze.Game.Joined.Renewal
