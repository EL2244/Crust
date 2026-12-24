import Mathlib
/-! # Finite distributions, smoothing and mixing by a flat matrix -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

/-- The standard Gaussian on the line. -/
noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1

/-- The standard Gaussian on `ι → ℝ`. -/
noncomputable def γ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => γ1

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (γ ι) := by unfold γ; infer_instance

noncomputable def He (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)

noncomputable def h (k : ℕ) (x : ℝ) : ℝ := He k x / √(k ! : ℝ)

/-- A distribution with finite support that is symmetric and has variance one. -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  val : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1
  neg : Ω ≃ Ω
  w_neg : ∀ ω, w (neg ω) = w ω
  val_neg : ∀ ω, val (neg ω) = -val ω
  var : ∑ ω, w ω * val ω ^ 2 = 1

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Law.E (L : Law Ω) (f : ℝ → ℝ) : ℝ := ∑ ω, L.w ω * f (L.val ω)

noncomputable def mehler (ρ y τ : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * τ) ^ 2 / (2 * (1 - ρ ^ 2)) + y ^ 2 / 2)

noncomputable def Law.f0 (L : Law Ω) (ρ y : ℝ) : ℝ := L.E (mehler ρ y)

noncomputable def Law.c (L : Law Ω) (ρ : ℝ) (k : ℕ) : ℝ := ρ ^ k * L.E (h k)

noncomputable def Law.d (L : Law Ω) (ρ : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else L.c ρ k

/-- The matrix is orthogonal, and all its entries have one size. -/
structure Flat (U : Matrix ι ι ℝ) : Prop where
  orth : Uᵀ * U = 1
  flat : ∀ a i, U a i ^ 2 = 1 / (Fintype.card ι : ℝ)

/-- A vector of signs. -/
def sgn (ε : ι → Bool) (a : ι) : ℝ := if ε a then 1 else -1

/-- The vector `y` with these signs. -/
def flip (ε : ι → Bool) (y : ι → ℝ) : ι → ℝ := fun a => sgn ε a * y a

noncomputable def avg (f : (ι → Bool) → ℝ) : ℝ := (∑ ε, f ε) / 2 ^ Fintype.card ι

noncomputable def Pi (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := avg fun ε => g (flip ε y)

def rot (U : Matrix ι ι ℝ) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := g (Uᵀ *ᵥ y)

noncomputable def Law.F (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∏ i, L.f0 ρ (x i))

noncomputable def Hm (m : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, h (m i) (x i)

noncomputable def chaos (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ m ∈ piAntidiag S K, a m * Hm m x

noncomputable def nsq (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : ℝ := ∑ m ∈ piAntidiag S K, a m ^ 2

noncomputable def dS (d : ℕ → ℝ) (S : Finset ι) (m : ι → ℕ) : ℝ := ∏ i ∈ S, d (m i)

noncomputable def FrK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x)

noncomputable def aRK (d : ℕ → ℝ) (r K : ℕ) : ℝ :=
  ∑ m ∈ piAntidiag (univ : Finset (Fin r)) K, ∏ i, d (m i) ^ 2

noncomputable def WS (U : Matrix ι ι ℝ) (S : Finset ι) (η : ι → Bool) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ a, sgn η a * U a i * U a j

noncomputable def opn {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ) M‖

noncomputable def betaS (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) : ℝ :=
  avg fun η => opn (WS U S η) ^ K

noncomputable def nrm {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℝ) (g : α → ℝ) : ℝ :=
  (∫ x, |g x| ^ p ∂μ) ^ (1 / p)

end Moulin.Proof.Renyi
