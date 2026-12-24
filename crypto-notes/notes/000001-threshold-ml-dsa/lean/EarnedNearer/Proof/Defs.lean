import EarnedNearer.Statement
import Common.Tools.Product
import Common.Tools.Renyi
/-! # Notions of the proof -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
variable {k ι Ω L : Type} [Fintype k] [Fintype ι]

/-- The part of the mean of F that lies on S = Z. -/
def part (μ : PMF Ω) (S : Ω → L) (F : Ω → ℝ≥0∞) (Z : L) : ℝ≥0∞ := mean μ fun ω => ind (S ω = Z) * F ω
/-- The second moment of the mean of F given S. -/
def condSq (μ : PMF Ω) (S : Ω → L) (F : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑' Z, part μ S F Z ^ 2 / (S <$> μ) Z
/-- The density of covariance U at y + u, on the coset of w. -/
def weight (A : Matrix k ι Fq) (U u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) : ℝ := if A *ᵥ red y = w then phi U (fun j => y j + u j) else 0
/-- The inner product under the covariance U. -/
def ip (U x d : ι → ℝ) : ℝ := ∑ j, x j * d j / U j
/-- The index q^n of the lattice. -/
def vol (k : Type) [Fintype k] : ℝ := (q : ℝ) ^ Fintype.card k
/-- The mean of the product of two positive parts that share the term b x. -/
def pairL (c b b' : ℝ) : ℝ≥0∞ := ∫⁻ x, (∫⁻ n, .ofReal (max (c + b * x + b' * n) 0) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1

theorem vol_pos : 0 < vol k := pow_pos (by norm_num [q]) _
theorem phi_nonneg (U x : ι → ℝ) : 0 ≤ phi U x := prod_nonneg fun _ _ => by unfold RimeCapped.dens; positivity
theorem phi_pos {U : ι → ℝ} (hU : ∀ j, 0 < U j) (x : ι → ℝ) : 0 < phi U x :=
  prod_pos fun j _ => by have := hU j; unfold RimeCapped.dens; positivity
theorem weight_nonneg (A : Matrix k ι Fq) (U u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) : 0 ≤ weight A U u w y := by
  unfold weight; split_ifs; exacts [phi_nonneg _ _, le_rfl]
end EarnedNearer
