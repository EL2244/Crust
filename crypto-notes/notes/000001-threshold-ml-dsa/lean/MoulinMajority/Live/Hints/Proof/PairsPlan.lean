import MoulinMajority.Live.Hints.Plan
/-! # Two low offsets: the steps -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games
open scoped ENNReal BigOperators

/-- The score in units of 16, rounded down. -/
def dn (r : ZMod 1024) : ℕ := ψ r / 16
/-- The rounded value of x, modulo 1,024. -/
def dig (x : Fq) : ZMod 1024 := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
/-- The law of the rounded score of a place that is drawn with the weight ρ to the power of that score. -/
def tiltedLaw (ρ : ℝ) : Polynomial ℝ := ∑ r, Polynomial.monomial (dn r) (ρ ^ dn r / ∑ r', ρ ^ dn r')
/-- One pair of offsets, at the shifts b and b'. -/
def OnePair : Prop := ∀ (ρ γ c z : ℝ) (m₀ m : ℕ) (H : ZMod 1024 → ℝ), 0 < ρ → ρ < 1 → 0 < z → z ≤ 1 → 0 ≤ γ → 0 ≤ c →
  (∀ D, (8184 * ∑ r, ρ ^ dn r * ρ ^ dn (r + D) + 1) / q ≤ H D) → (∀ D, γ * H D ≤ 8184 / q * ρ ^ 930 * ∑ r, ρ ^ dn r) →
  (∀ j ≤ m, (tiltedLaw ρ ^ m₀).coeff j ≤ c) → ∀ a b b' : Fin (6 * 256) → ZMod 1024,
  under a (fun r => ind (∑ i, dn ((r + b) i) ≤ m ∧ ∑ i, dn ((r + b') i) ≤ m)) ≤
    .ofReal (ρ⁻¹ ^ (2 * m) * (c / (1 - ρ ^ 2) + z⁻¹ ^ m₀ * (1 - γ * (1 - z)) ^ 1536) * ∏ i, H (b' i - b i))
/-- The moment over the matrix. -/
def Moment : Prop := ∀ (H : ZMod 1024 → ℝ) (p : ℕ) (μ : ℝ), (∀ D, 0 ≤ H D) → 0 ≤ μ →
  (∀ c, 𝔼 x : Fq, H (dig x + c) ^ (2 * p) ≤ μ ^ 2) → (∀ c, 𝔼 x : Fq, H (2 * dig x + c) ^ p ≤ μ) →
  ∀ n n' : Fin 8192, n ≠ n' → 𝔼 A : Mat, (∏ i, H (step A n' i - step A n i)) ^ p ≤ μ ^ 1536
/-- The law of a rounded value. -/
def DigitLaw : Prop := ∀ (φ : ZMod 1024 → ℝ) (B : ℝ), (∀ r, φ r ≤ B) → 𝔼 x : Fq, φ (dig x) ≤ (8184 * ∑ r, φ r + B) / q
def ratio : ℝ := 1349 / 1350
/-- The numbers on the correlation of two places. -/
def Correlation (μ : ℝ) : Prop := ∃ H : ZMod 1024 → ℝ, (∀ D, (8184 * ∑ r, ratio ^ dn r * ratio ^ dn (r + D) + 1) / q ≤ H D) ∧
  (∀ D, 0.51 * H D ≤ 8184 / q * ratio ^ 930 * ∑ r, ratio ^ dn r) ∧
  (∀ c, 𝔼 x : Fq, H (dig x + c) ^ (2 * 20) ≤ μ ^ 2) ∧ ∀ c, 𝔼 x : Fq, H (2 * dig x + c) ^ 20 ≤ μ
/-- No rounded sum of 640 places is likely. -/
def Flatness (c : ℝ) : Prop := ∀ j ≤ 78600, (tiltedLaw ratio ^ 640).coeff j ≤ c
end MoulinMajority.Live.Hints
