import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (gaussian ι) := by unfold gaussian; infer_instance

noncomputable def He' (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)

noncomputable def h' (k : ℕ) (x : ℝ) : ℝ := He' k x / √(k ! : ℝ)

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

noncomputable def mehler' (ρ y τ : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * τ) ^ 2 / (2 * (1 - ρ ^ 2)) + y ^ 2 / 2)

noncomputable def Law.f0 (L : Law Ω) (ρ y : ℝ) : ℝ := L.E (mehler' ρ y)

noncomputable def Law.c (L : Law Ω) (ρ : ℝ) (k : ℕ) : ℝ := ρ ^ k * L.E (h' k)

noncomputable def Law.d (L : Law Ω) (ρ : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else L.c ρ k

noncomputable def Pi (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := Graupel.Rejection.Abstract.average fun ε => g (Graupel.Rejection.Abstract.flip ε y)

def rot (U : Matrix ι ι ℝ) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := g (Uᵀ *ᵥ y)

noncomputable def Law.F (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∏ i, L.f0 ρ (x i))

noncomputable def Hm (m : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, h' (m i) (x i)

noncomputable def chaos (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ m ∈ piAntidiag S K, a m * Hm m x

noncomputable def nsq (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : ℝ := ∑ m ∈ piAntidiag S K, a m ^ 2

noncomputable def dS (d : ℕ → ℝ) (S : Finset ι) (m : ι → ℕ) : ℝ := ∏ i ∈ S, d (m i)

noncomputable def FrK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x)

noncomputable def aRK (d : ℕ → ℝ) (r K : ℕ) : ℝ :=
  ∑ m ∈ piAntidiag (univ : Finset (Fin r)) K, ∏ i, d (m i) ^ 2

noncomputable def WS (U : Matrix ι ι ℝ) (S : Finset ι) (η : ι → Bool) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ a, sign η a * U a i * U a j

noncomputable def opn {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ) M‖

noncomputable def betaS (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) : ℝ :=
  Graupel.Rejection.Abstract.average fun η => opn (WS U S η) ^ K

noncomputable def nrm {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℝ) (g : α → ℝ) : ℝ :=
  (∫ x, |g x| ^ p ∂μ) ^ (1 / p)

end Mldsa.LawG
