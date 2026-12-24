import Mathlib.Probability.ProductMeasure
import Common.LowBits.Statement
/-! # The share of atypical keys, in the mean over random functions

The claims of `Common.LowBits` for fixed functions pay the term `atypical`: the share of keys whose signer gives up or meets a zero
challenge on more than half of all messages, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise on `H` and ExpandA. Here both functions are drawn uniformly, `H` as
a whole table with independent values. In that mean the term is small for stock keys and a loop of `814 ≤ L ≤ 2^64` passes. A loop
with no bound is outside. So in a bound that holds for all fixed functions, this term gives way to a number.

The means are over games with fixed functions, in which a program may depend on the table. They close this term only: such a
program finds a collision of `H` with no call, so terms on `H` alone need programs that read it by calls. For programs
whose only oracle is `H` the mean is the random oracle game (`Witness.tie`). A chance that is not measurable in the table has a lower integral that can be 0, so `Outer` or
`Signed` is the form to quote. The claims say nothing of SHAKE256 or SHAKE128. -/
noncomputable section
namespace Common.LowBits.Mean
open Classical Finset MeasureTheory
open scoped BigOperators

/-- The uniform distribution on tables of `H`. -/
def tables : Measure (Bytes → Out) := Measure.infinitePi fun _ => (unif Out).toMeasure
/-- The share of atypical stock keys under the hash `H`, in the mean over a uniform ExpandA. -/
def share (pre : Bytes) (L : ℕ) (H : Bytes → Out) : ℝ := 𝔼 E : Rho → Mat, atypical (.plain H E) pre Stock.key L
/-- That share is a measurable function of the table, and its mean is at most `2^-203`. -/
def Small : Prop := ∀ (pre : Bytes) (L : ℕ), 814 ≤ L → L ≤ 2 ^ 64 →
  Measurable (share pre L) ∧ ∫⁻ H, .ofReal (share pre L H) ∂tables ≤ .ofReal (1 / 2 ^ 203)
/-- How a bound for all fixed functions closes. The functions `f` and `g` of the table are means over ExpandA. If `f` is at most `g` plus
`n` times the share plus a constant at each table, the share gives way to its mean. The integrals are lower integrals, and the right
side cuts `g` at 0 at each table. -/
def Closes : Prop := ∀ (pre : Bytes) (L n : ℕ) (f g : (Bytes → Out) → ℝ) (c : ℝ), 814 ≤ L → L ≤ 2 ^ 64 → 0 ≤ c →
  (∀ H, f H ≤ g H + n * share pre L H + c) →
  ∫⁻ H, .ofReal (f H) ∂tables ≤ ∫⁻ H, .ofReal (g H) ∂tables + .ofReal (n / 2 ^ 203 + c)
/-- The outer form, for any `f`: under a measurable `G` in place of `g`, a measurable `F` above `f` meets the bound. -/
def Outer : Prop := ∀ (pre : Bytes) (L n : ℕ) (f G : (Bytes → Out) → ℝ) (c : ℝ), 814 ≤ L → L ≤ 2 ^ 64 → 0 ≤ c → Measurable G →
  (∀ H, f H ≤ G H + n * share pre L H + c) → ∃ F : (Bytes → Out) → ℝ, Measurable F ∧ (∀ H, f H ≤ F H) ∧
    ∫⁻ H, .ofReal (F H) ∂tables ≤ ∫⁻ H, .ofReal (G H) ∂tables + .ofReal (n / 2 ^ 203 + c)
/-- The form with true means, for integrable `f` and `g`. Signed terms in `g` are not cut. -/
def Signed : Prop := ∀ (pre : Bytes) (L n : ℕ) (f g : (Bytes → Out) → ℝ) (c : ℝ), 814 ≤ L → L ≤ 2 ^ 64 →
  (∀ H, f H ≤ g H + n * share pre L H + c) → Integrable f tables → Integrable g tables →
  ∫ H, f H ∂tables ≤ ∫ H, g H ∂tables + (n / 2 ^ 203 + c)
end Common.LowBits.Mean
