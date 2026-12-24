import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The projection lemma: definitions and the statements of the steps of its proof.

The route takes a = 2.5/b^2 and the periodised Gaussian Theta(x) = sum_k exp(-a (x + k Q)^2), which is at least
exp(-a (x mod Q)^2). Poisson summation gives Theta(x) = sum_n c_n cos(2 pi n x/Q) with c_n >= 0. A ternary entry has
characteristic function cos^2(t/2), so the mean of Theta over one row is at most sum_n c_n prod_i cos^2(pi n u_i/Q).
Weighted AM-GM reduces this to one coordinate, in three cases: s = 1, 1 < s <= 2 and s >= 2, with s u^2 = b^2. The
row constant is rho = 0.54109 for Q >= 4 b. -/

open scoped ENNReal BigOperators Real

namespace Common.Projection

/-- The centred representative of x mod Q, in (-Q/2, Q/2]. -/
def cm (Q : ℕ) (x : ℤ) : ℤ := if 2 * (x % (Q : ℤ)) ≤ Q then x % (Q : ℤ) else x % (Q : ℤ) - Q

/-- A ternary entry from two coin bits: 0 with probability 1/2, +1 and -1 with 1/4 each. -/
def tdec : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- The squared norm of x mod± Q, for an integer vector. -/
noncomputable def nsq {ι : Type} [Fintype ι] (Q : ℕ) (v : ι → ℤ) : ℝ := ∑ i, ((cm Q (v i) : ℤ) : ℝ) ^ 2

/-- The image of v under a matrix of ternary entries (entries given as coins in Fin 4). -/
def proj {ι κ : Type} [Fintype ι] (M : κ → ι → Fin 4) (v : ι → ℤ) : κ → ℤ :=
  fun r => ∑ i, tdec (M r i) * v i

/-- The periodised Gaussian Theta_a,Q(x) = sum_k exp(-a (x + k Q)^2). -/
noncomputable def theta (a Q x : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-a * (x + k * Q) ^ 2)

/-- Its Fourier coefficients c_n = sqrt(pi/a)/Q exp(-pi^2 n^2/(a Q^2)). -/
noncomputable def cf (a Q : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (π / a) / Q * Real.exp (-(π ^ 2 * (n : ℝ) ^ 2) / (a * Q ^ 2))

/-- The per-row constant. -/
noncomputable def rho : ℝ := 54109 / 100000

/-- The scale a = 2.5/b^2. -/
noncomputable def sc (b : ℝ) : ℝ := 5 / (2 * b ^ 2)

/-- Hop 1 (Jacobi's formula): Theta(x) = sum_n c_n cos(2 pi n x/Q). -/
def Poisson : Prop := ∀ a Q : ℝ, 0 < a → 0 < Q → ∀ x : ℝ,
  HasSum (fun n : ℤ => cf a Q n * Real.cos (2 * π * n * x / Q)) (theta a Q x)

/-- Hop 2: the mean of Theta over one ternary row (entries from coins in Fin 4, tdec). -/
def RowMean : Prop := ∀ (m : ℕ) (a Q : ℝ), 0 < a → 0 < Q → ∀ (v : Fin m → ℤ) (y : ℤ),
  (∑ r : Fin m → Fin 4, theta a Q ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ)) / 4 ^ m =
    ∑' n : ℤ, cf a Q n * Real.cos (2 * π * n * y / Q) * ∏ i, Real.cos (π * n * v i / Q) ^ 2

/-- Hop 3a, s = 1: a coordinate with b <= |u| <= Q/2. -/
def CaseA : Prop := ∀ (Q b : ℝ), 0 < b → 4 * b ≤ Q → ∀ u : ℝ, b ≤ |u| → 2 * |u| ≤ Q →
  Summable (fun n : ℤ => cf (sc b) Q n * Real.cos (π * n * u / Q) ^ 2) ∧
  ∑' n : ℤ, cf (sc b) Q n * Real.cos (π * n * u / Q) ^ 2 ≤ rho

/-- Hop 3b, 1 <= s <= 2 with s u^2 = b^2. -/
def CaseB : Prop := ∀ (Q b : ℝ), 0 < b → 4 * b ≤ Q → ∀ (u s : ℝ), 1 ≤ s → s ≤ 2 → s * u ^ 2 = b ^ 2 →
  Summable (fun n : ℤ => cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s) ∧
  ∑' n : ℤ, cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s ≤ rho

/-- Hop 3c, s >= 2 with s u^2 = b^2. -/
def CaseC : Prop := ∀ (Q b : ℝ), 0 < b → 4 * b ≤ Q → ∀ (u s : ℝ), 2 ≤ s → s * u ^ 2 = b ^ 2 →
  Summable (fun n : ℤ => cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s) ∧
  ∑' n : ℤ, cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s ≤ rho

/-- Hop 4: one row, E Theta(<pi,v> + y) <= rho when |v mod+- Q| >= b and Q >= 4 b. -/
def RowBound : Prop := ∀ (m : ℕ) (Q : ℕ) (b : ℝ), 0 < b → 4 * b ≤ Q → ∀ (v : Fin m → ℤ) (y : ℤ),
  b ^ 2 ≤ nsq Q v →
  (∑ r : Fin m → Fin 4, theta (sc b) Q ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ)) / 4 ^ m ≤ rho

end Common.Projection
