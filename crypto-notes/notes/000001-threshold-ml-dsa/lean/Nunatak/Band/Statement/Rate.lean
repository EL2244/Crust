import Nunatak.Band.Statement.Online
/-! # How often an attempt passes

The test reads `δ = c t₀`: where `δ` is large, more coefficients may take a hint, and more of them join the band. So a lower
bound on the chance of a pass needs a premise on the key and the hash. Call a challenge `c` *calm* for `t` if the mean of `|δ|`
over the 1,536 coefficients is at most 14,000. For a uniform `t₀` this mean is about 13,220, with a deviation of about 300, and
99.5% of 40,000 random pairs of key and challenge were calm (measured by code/calc/variants/unsent_bits_costs.py, not claimed). A simulated view with a calm challenge passes
with chance at least `1/10` (`FlatPasses`), and a true attempt lies within `lossOf A` of a simulated one (`AttemptPasses`).
So the rate of this file has a number only under a premise on `calmShare`, and its one witness has the zero key.
`Statement.StockKey.LinearPass` gives another under a premise on the mean size of `δ`.
`Statement.StockKey` bounds the mean of the share over stock keys and a uniform table in place of ExpandA, by 0.035 alone, and no
claim bounds it for a given key. The share varies with the key: among 4,000 random keys, on 500 challenges each, one in 100 had 0.95 or less and the lowest 0.83
(measured by the same script, not claimed).
That script computes the chance of a pass as 0.174, and the bound here is coarser. It reads the cap of 190 and the limit of 55
hints: with a cap of 0 it is false. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Common
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

/-- The challenge `c` is calm for `t`: the coefficients of `δ = c t₀` sum in absolute value to at most `14,000 · 1,536`. -/
def Calm (t : Vec 6 Fq) (c : Fin 256 → ℤ) : Prop := ∑ k, |scale c (low t) k| ≤ 21504000
/-- The share of all values of `w₁` whose challenge on `μ` is calm for `t`. It is a premise on the key and the hash. -/
def calmShare (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  Env.closed.Pr ((fun w1 => Calm t (cOf H mu w1)) <$> sample (unif (Vec 6 (ZMod 16))))
/-- **A simulated view passes** with chance at least a tenth of the calm share, whatever the adversary names. -/
def FlatPasses : Prop := ∀ (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes),
  calmShare H t mu / 10 ≤ Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu)
/-- **An attempt passes**, and so gives a signature, with chance at least a tenth of the calm share less `lossOf A`, for a
short key and whatever the adversary names. The mean of `min 1 (lossOf A)` over a uniform matrix is at most `2^-199` (`Small`). -/
def AttemptPasses : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  calmShare H (image A s) mu / 10 - lossOf A ≤ Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu)
end Nunatak.Band
