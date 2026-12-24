import Ml87.Common.MLDSA
-- A copy of `Common.Dist` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Distributions and distances

The distributions of keys, nonces and noise, and the three ways in which proofs compare two distributions: statistical
distance, a bound on the ratio of masses (max-divergence), and Rényi divergence. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β : Type} {n N : ℕ}

/-- The discrete Gaussian on `ℤ`, with mass in proportion to `exp(-(x - u)^2/(2 s^2))`. For `s ≠ 0` the sum is finite.
The width `s` is a standard deviation parameter, and papers that write `exp(-π x^2/σ^2)` have `σ = √(2π) s`.
At `s = 0` the value is the point mass at 0, which means nothing, so claims ask for a positive width. -/
def gauss (s : ℝ) (u : ℝ := 0) : PMF ℤ :=
  let w : ℤ → ENNReal := fun x => .ofReal (Real.exp (-(x - u) ^ 2 / (2 * s ^ 2)))
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else pure 0
/-- A pair with independent Gaussian coefficients, of width `s1` in the first part and `s2` in the second. -/
def gauss₂ (s1 s2 : ℝ) : PMF Pair := do pure (← each _ fun _ => gauss s1, ← each _ fun _ => gauss s2)
/-- A vector with coefficients uniform on `[-w, w]`, read modulo `q`. -/
def box (n w : ℕ) : PMF (Vec n Fq) := (fun v i => ((v i).val - w : Fq)) <$> unif (Vec n (Fin (2 * w + 1)))
/-- The distribution of drawing from `p` again until the value passes the test, or `p` itself if no value can pass.
A claim that reads it must exclude the second case or hold in it. -/
def given (p : PMF β) (test : β → Prop) : PMF β :=
  if h : ∃ x ∈ {x | test x}, x ∈ p.support then p.filter _ h else p
/-- The mean of `g` under `p`. -/
def mean (p : PMF β) (g : β → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * g x
/-- A pair whose coefficients are independent, with the distribution `p1 i` at place `i` of the first part and `p2 i` at
place `i` of the second. -/
def indep₂ (p1 : Fin (7 * 256) → PMF ℤ) (p2 : Fin (8 * 256) → PMF ℤ) : PMF Pair := do pure (← each _ p1, ← each _ p2)
/-- The uniform distribution on the integers `lo, .., lo + w`. -/
def interval (lo : ℤ) (w : ℕ) : PMF ℤ := (fun v : Fin (w + 1) => lo + v.val) <$> unif (Fin (w + 1))
/-- The distribution of the sum of independent draws from `p` and `p'` (convolution). -/
def conv [Add β] (p p' : PMF β) : PMF β := do pure ((← p) + (← p'))

/-- Statistical distance: the largest gap between the probabilities of an event. -/
def statDist (p p' : PMF β) : ℝ := ⨆ E : Set β, |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal|
/-- No mass of `p` passes `k` times that of `p'`. So each event is at most `k` times as likely under `p`. -/
def RatioLe (k : ℝ≥0∞) (p p' : PMF β) : Prop := ∀ x, p x ≤ k * p' x
/-- The sum `∑ p(x)^a / p'(x)^(a - 1)`. Its power `1/(a - 1)` is the Rényi divergence `R_a(p ‖ p')` of order `a > 1`, and
each event has `p(E)^a ≤ renyi a p p' · p'(E)^(a - 1)` if the sum is finite. It is `⊤` where the support of `p` leaves that
of `p'`, so bounds on it are stated in `ℝ≥0∞`. -/
def renyi (a : ℝ) (p p' : PMF β) : ℝ≥0∞ := ∑' x, p x ^ a / p' x ^ (a - 1)
end Common
