import Sylvanite.Spec.Oracle
/-! Sub-Gaussian vectors and the tail bounds for quadratic forms that the success rates use. -/
open Matrix
namespace Sylvanite.Live

/-- Every linear form `θ ⬝ X` has at most the moment generating function of a centred normal
variable of variance `v ‖θ‖²`. -/
def SubG {α ι : Type} [Fintype ι] (p : PMF α) (X : α → ι → ℝ) (v : ℝ) : Prop :=
  ∀ θ : ι → ℝ, (Ex p fun a => ENNReal.ofReal (Real.exp (θ ⬝ᵥ X a)))
    ≤ ENNReal.ofReal (Real.exp (v * (θ ⬝ᵥ θ) / 2))

/-- Tail of `‖B X + c‖²` from `‖B‖² ≤ s`, `‖B‖_F² ≤ 2 s n` and `‖c‖² ≤ C`. -/
def QuadTail : Prop :=
  ∀ {α ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF α} {X : α → ι → ℝ} {v : ℝ}, SubG p X v → 0 < v →
    ∀ (B : Matrix κ ι ℝ) (c : κ → ℝ) {s C u : ℝ} {n : ℕ} (T : ℝ), 0 < s → 0 ≤ u → u < 1 →
    (∀ x, ∑ i, (B *ᵥ x) i ^ 2 ≤ s * ∑ j, x j ^ 2) → ∑ i, ∑ j, B i j ^ 2 ≤ 2 * s * n →
    ∑ i, c i ^ 2 ≤ C →
    Pr p (fun a => T < ∑ i, ((B *ᵥ X a) i + c i) ^ 2) ≤
      ENNReal.ofReal ((1 - u)⁻¹ ^ n * Real.exp (u / (2 * v * s) * (C / (1 - u) - T)))

/-- The same from `‖B‖² ≤ s`, `‖B‖_F² ≤ F` and `‖Bᵀ B‖_F² ≤ V`. -/
def QuadTailV : Prop :=
  ∀ {α ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF α} {X : α → ι → ℝ} {v : ℝ}, SubG p X v → 0 < v →
    ∀ (B : Matrix κ ι ℝ) (c : κ → ℝ) {s F V C u : ℝ} (T : ℝ), 0 < s → 0 ≤ u → u < 1 →
    (∀ x, ∑ i, (B *ᵥ x) i ^ 2 ≤ s * ∑ j, x j ^ 2) → ∑ i, ∑ j, B i j ^ 2 ≤ F →
    ∑ j, ∑ k, (Bᵀ * B) j k ^ 2 ≤ V → ∑ i, c i ^ 2 ≤ C →
    Pr p (fun a => T < ∑ i, ((B *ᵥ X a) i + c i) ^ 2) ≤
      ENNReal.ofReal (Real.exp (u / (2 * v * s) * (v * F + C / (1 - u) - T)
        + (u / (2 * s)) ^ 2 * V / (1 - u)))

end Sylvanite.Live
