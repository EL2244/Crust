import Mathlib

/-! # Glaze, lemma 1: the comb

The joint test opens the sum of the parties' scores plus a secret exponential variable `E`. Glaze makes `E` cheaply as
`E = K ln 2 + ε_J`: the integer `K` is read off a chain of fair secret bits, so that `Pr[K = i] = 2^{-(i+1)}`, and `ε_J` is
the entry at a uniform secret index `J` of a public table of `N` values in `[0, ln 2)`. This law is not exponential, but
after the honest party's normal dither `δ` of mean `-D²/2` and deviation `D` is added, it is exponential up to a small
ripple.

Let `E_∞` put mass `2^{-(K+1)}/N` on `K ln 2 + ε_J` for every integer `K` and index `J`. It is not a probability: it
extends the chain to negative `K` so that its density is periodic against `e^{-x}`. Put `φ_k = 2πk/ln 2` and
`c_k = Σ_J e^{ε_J(1 - iφ_k)} / Σ_J e^{ε_J}`. The lemma: `E_∞ + δ` has density `C e^{-x}(1 + e(x))` with
`C = mean(e^{ε_J})/(2 ln 2)` and `|e(x)| ≤ 2 Σ_{k ≥ 1} |c_k| e^{-φ_k² D²/2}`.

**Model.** Real arithmetic, as in `proofs/glaze.md`. The table is any list of real values. The figures of the table in use,
128 integers rounded from a real table with `c_k = 0` for `k = 1, …, 47`, are in `Statement/CombTable`. The real
chain cuts `K` to `0 ≤ K < n` and sends the last word out of the window; `E_∞` extends it to every integer, and the missing
terms are in `Statement/Attempt`. -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real

/-- The law `E_∞`: mass `2^{-(K+1)}/N` at `K ln 2 + ε_J`, for every integer `K` and index `J` of the table `ε`. -/
def tableLaw (N : ℕ) (table : Fin N → ℝ) : Measure ℝ :=
  Measure.sum fun p : ℤ × Fin N =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(p.1 + 1)) / N) • Measure.dirac (p.1 * log 2 + table p.2)

/-- The dither `δ`: normal with mean `-D²/2` and variance `D²`. -/
def dither (D : ℝ) : Measure ℝ := gaussianReal (-D ^ 2 / 2) (D ^ 2).toNNReal

/-- The density of `E_∞ + δ` at `x`: the sum over the atoms of the table's law of the dither's density. -/
def combDensity (N : ℕ) (table : Fin N → ℝ) (D x : ℝ) : ℝ :=
  ∑' K : ℤ, ∑ J, (2 : ℝ) ^ (-(K + 1)) / N * gaussianPDFReal (-D ^ 2 / 2) (D ^ 2).toNNReal (x - (K * log 2 + table J))

/-- The frequency `φ_k = 2πk/ln 2` of the `k`-th Fourier coefficient over the period `ln 2`. -/
def freq (k : ℤ) : ℝ := 2 * π * k / log 2

/-- `c_k = Σ_J e^{ε_J(1 - iφ_k)} / Σ_J e^{ε_J}`. -/
def coeff {N : ℕ} (table : Fin N → ℝ) (k : ℤ) : ℂ :=
  (∑ J, Complex.exp (table J * (1 - Complex.I * freq k))) / ∑ J, (exp (table J) : ℂ)

/-- `C = mean(e^{ε_J})/(2 ln 2)`. -/
def level {N : ℕ} (table : Fin N → ℝ) : ℝ := (∑ J, exp (table J)) / N / (2 * log 2)

/-- The bound on the ripple, `ε(D) = 2 Σ_{k ≥ 1} |c_k| e^{-φ_k² D²/2}`. -/
def ripple {N : ℕ} (table : Fin N → ℝ) (D : ℝ) : ℝ :=
  2 * ∑' k : ℕ, ‖coeff table (k + 1)‖ * exp (-freq (k + 1) ^ 2 * D ^ 2 / 2)

/-- **The density.** `E_∞ + δ`, the convolution of the table's law with the dither, has density `combDensity`. -/
def CombLaw : Prop := ∀ (N : ℕ) (table : Fin N → ℝ) (D : ℝ), 0 < N → D ≠ 0 →
  Measure.conv (tableLaw N table) (dither D) = volume.withDensity fun x => ENNReal.ofReal (combDensity N table D x)

/-- **Lemma 1 (the comb).** The density of `E_∞ + δ` is `C e^{-x}(1 + e(x))` with `|e(x)| ≤ ε(D)` at every `x`. -/
def Comb : Prop := ∀ (N : ℕ) (table : Fin N → ℝ) (D : ℝ), 0 < N → D ≠ 0 →
  ∃ e : ℝ → ℝ, ∀ x, combDensity N table D x = level table * exp (-x) * (1 + e x) ∧ |e x| ≤ ripple table D

end Glaze
