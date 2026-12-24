import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.HermSpec

def Rec : Prop := (∀ x, He' 0 x = 1) ∧ (∀ x, He' 1 x = x) ∧
  ∀ k x, He' (k + 2) x = x * He' (k + 1) x - (k + 1 : ℝ) * He' k x
def Deriv : Prop := ∀ k x, HasDerivAt (He' (k + 1)) ((k + 1 : ℝ) * He' k x) x
def Parity : Prop := ∀ k x, He' k (-x) = (-1) ^ k * He' k x
def PolyMem : Prop := ∀ (P : Polynomial ℝ) (p : ℝ≥0), MemLp (fun x => P.eval x) p gaussian₁
def HMem : Prop := ∀ (k : ℕ) (p : ℝ≥0), MemLp (He' k) p gaussian₁ ∧ MemLp (h' k) p gaussian₁
def Stein : Prop := ∀ (k : ℕ) (P : Polynomial ℝ),
  ∫ x, He' (k + 1) x * P.eval x ∂gaussian₁ = ∫ x, He' k x * P.derivative.eval x ∂gaussian₁
def Moments : Prop := ∀ j : ℕ, ∫ x, x ^ (2 * j) ∂gaussian₁ = ((2 * j - 1)‼ : ℝ) ∧ ∫ x, x ^ (2 * j + 1) ∂gaussian₁ = 0
def Ortho : Prop := ∀ j k, ∫ x, h' j x * h' k x ∂gaussian₁ = if j = k then 1 else 0
def Wick' : Prop := ∀ (k : ℕ) (x : ℝ), ((He' k x : ℝ) : ℂ) = ∫ g, ((x : ℂ) + Complex.I * (g : ℝ)) ^ k ∂gaussian₁
def GenC' : Prop := ∀ (x : ℝ) (s : ℂ),
  HasSum (fun k => ((He' k x : ℝ) : ℂ) * s ^ k / (k ! : ℂ)) (Complex.exp (s * x - s ^ 2 / 2))

def Mehler' : Prop := ∀ ρ y τ : ℝ, 0 ≤ ρ → ρ < 1 →
  HasSum (fun k => ρ ^ k * h' k y * h' k τ) (mehler' ρ y τ)
def MehlerInt : Prop := ∀ (ρ τ : ℝ) (k : ℕ), 0 ≤ ρ → ρ < 1 →
  ∫ y, mehler' ρ y τ * h' k y ∂gaussian₁ = ρ ^ k * h' k τ
def MehlerL2 : Prop := ∀ ρ τ : ℝ, 0 ≤ ρ → ρ < 1 → MemLp (fun y => mehler' ρ y τ) 2 gaussian₁ ∧
  Tendsto (fun n => ∫ y, (mehler' ρ y τ - ∑ k ∈ range n, ρ ^ k * h' k y * h' k τ) ^ 2 ∂gaussian₁) atTop (𝓝 0)
def MehlerBdd : Prop := ∀ ρ y τ : ℝ, 0 ≤ ρ → ρ < 1 →
  0 < mehler' ρ y τ ∧ mehler' ρ y τ ≤ (√(1 - ρ ^ 2))⁻¹ * Real.exp (τ ^ 2 / 2)
def LowCoeffs : Prop := ∀ (Ω : Type) [Fintype Ω] (L : Law Ω) (ρ : ℝ),
  L.c ρ 0 = 1 ∧ L.c ρ 1 = 0 ∧ L.c ρ 2 = 0 ∧ ∀ k, Odd k → L.c ρ k = 0
def F0 : Prop := ∀ (Ω : Type) [Fintype Ω] (L : Law Ω) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
  (∀ y, HasSum (fun k => L.d ρ k * h' k y) (L.f0 ρ y - 1)) ∧
  (∀ k, ∫ y, L.f0 ρ y * h' k y ∂gaussian₁ = L.c ρ k) ∧
  (∀ p : ℝ≥0∞, MemLp (L.f0 ρ) p gaussian₁) ∧ Continuous (L.f0 ρ) ∧
  Tendsto (fun n => ∫ y, (L.f0 ρ y - 1 - ∑ k ∈ range n, L.d ρ k * h' k y) ^ 2 ∂gaussian₁) atTop (𝓝 0) ∧
  HasSum (fun k => L.d ρ k ^ 2) (∫ y, (L.f0 ρ y - 1) ^ 2 ∂gaussian₁)

noncomputable def mq {ι : Type} [Fintype ι] (q : ℕ) (y : ι → ℝ) : ℝ :=
  (∑ a, y a ^ q) / (Fintype.card ι : ℝ)

def Closed : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ)
  (y : ι → ℝ), FrK d U 1 k y = d k * ∑ i, Graupel.Rejection.Abstract.average fun ε => h' k ((Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) i)
def Cosh : Prop := ∀ w : ℂ, ‖Complex.cosh w * Complex.exp (-w ^ 2 / 2)‖ ≤ Real.exp (‖w‖ ^ 4 / 6)
noncomputable def l5 (H : ℕ) (dk : ℝ) (k : ℕ) (R e2 t4 : ℝ) : ℝ :=
  H * |dk| * √(k ! : ℝ) * (R ^ k)⁻¹ * Real.exp (R ^ 2 * e2 / 2 + R ^ 4 * t4 / (6 * H))
def L5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ),
  Flat U → ∀ (k : ℕ) (R : ℝ) (y : ι → ℝ), 0 < R →
  |FrK d U 1 k y| ≤ l5 (Fintype.card ι) (d k) k R |mq 2 y - 1| (mq 4 y)
def M2Tail : Prop := ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ℝ), 0 ≤ x →
  (gaussian ι).real {y | 2 * √(x / Fintype.card ι) + 2 * x / Fintype.card ι < |mq 2 y - 1|} ≤ 2 * Real.exp (-x)
def MaxTail : Prop := ∀ (ι : Type) [Fintype ι] (L : ℝ), 0 ≤ L →
  (gaussian ι).real {y | ∃ a, L < |y a|} ≤ 2 * Fintype.card ι * Real.exp (-L ^ 2 / 2)
noncomputable def E4 (θ L : ℝ) : ℝ := ∫ y in Set.Icc (-L) L, Real.exp (θ * y ^ 4) ∂gaussian₁
def M4Tail : Prop := ∀ (ι : Type) [Fintype ι] [Nonempty ι] (θ L t : ℝ), 0 ≤ θ →
  (gaussian ι).real {y | (∀ a, |y a| ≤ L) ∧ t < mq 4 y} ≤
           Real.exp (-(θ * Fintype.card ι * t)) * E4 θ L ^ Fintype.card ι
def E4Bound : Prop := ∀ (θ L0 L : ℝ) (J : ℕ), 0 ≤ θ → 0 ≤ L0 → L0 ≤ L → 2 * θ * L0 ^ 2 < 1 →
  E4 θ L ≤ ∑ j ∈ range J, θ ^ j * ((4 * j - 1)‼ : ℝ) / (j ! : ℝ)
    + θ ^ J * ((4 * J - 1)‼ : ℝ) / (J ! : ℝ) / ((1 - 2 * θ * L0 ^ 2) ^ (2 * J) * √(1 - 2 * θ * L0 ^ 2))
    + (L - L0) * (4 / 5) * max (Real.exp (θ * L0 ^ 4 - L0 ^ 2 / 2)) (Real.exp (θ * L ^ 4 - L ^ 2 / 2))
def L5Tail : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ℕ → ℝ)
  (U : Matrix ι ι ℝ), Flat U → ∀ (Ks : Finset ℕ) (R : ℕ → ℝ) (x θ L t4 τ : ℝ),
  (∀ k ∈ Ks, 0 < R k) → 0 ≤ x → 0 ≤ θ → 0 ≤ L →
  ∑ k ∈ Ks, l5 (Fintype.card ι) (d k) k (R k)
    (2 * √(x / Fintype.card ι) + 2 * x / Fintype.card ι) t4 ≤ τ →
  (gaussian ι).real {y | τ < |∑ k ∈ Ks, FrK d U 1 k y|} ≤ 2 * Real.exp (-x)
           + 2 * Fintype.card ι * Real.exp (-L ^ 2 / 2)
           + Real.exp (-(θ * Fintype.card ι * t4)) * E4 θ L ^ Fintype.card ι
def Shells : Prop := ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  (g : α → ℝ) (p P : ℝ) (n : ℕ) (τ e : ℕ → ℝ), Measurable g → 0 < p → p < P →
  Integrable (fun y => |g y| ^ P) μ → (∀ i, 0 ≤ τ i) → (∀ i ≤ n, μ.real {y | τ i < |g y|} ≤ e i) →
  Integrable (fun y => |g y| ^ p) μ ∧
  ∫ y, |g y| ^ p ∂μ ≤ τ 0 ^ p + ∑ i ∈ range n, e i * τ (i + 1) ^ p
    + (∫ y, |g y| ^ P ∂μ) ^ (p / P) * e n ^ (1 - p / P)
def FrKMem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ)
  (p : ℝ≥0), Continuous (FrK d U 1 k) ∧ MemLp (FrK d U 1 k) p (gaussian ι)

end Mldsa.LawG.HermSpec
