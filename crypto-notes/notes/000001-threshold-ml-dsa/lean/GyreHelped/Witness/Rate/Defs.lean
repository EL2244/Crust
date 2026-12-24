import GyreHelped.Statement.Attempt
import Common.Regularity.Statement
import Common.Tools.Mean
import Gyre.Online.Proof.Plan
/-! # How often one attempt of helped Gyre passes

An attempt passes when its view meets the four clauses of the public test (`Passes`). Three of them keep each coefficient in a
window, and the other, (T3), limits the hints to 55. How often a coefficient takes a hint depends on the size of `c t₀`, so the rate
depends on the hash and the key through the *load*: the mean sum of the squares of `c t₀` over uniform high bits, on a scale
where 1 leaves no bound. It depends on the matrix through `fine A`, the irregularity that the bounds on forgery read too, which bounds
how far the windows tell `A y` from a uniform vector.

* `Often`: for every hash, matrix, short key, `D` and `μ`, an attempt passes with chance at least `(1 - load)/8 - 7/2 fine A`.
* `Floor`: so under a fresh key, and after the worst `D` for each key, it passes with chance at least an eighth of one less the mean
  load, less twice the term for the matrix of the bounds on forgery. Both are premises on a fixed ExpandA.
* `Table`: for every hash and message, over a uniform table in place of ExpandA, the mean load is at most `0.575` and the rate at least
  `0.053`. So for every hash some ExpandA meets both premises with numbers (`Met`).

The crate `code/gyre-helped` measures a rate of about 0.18 (the rows accept of `benchmarks/designs/gyre-helped.md`); these bounds are coarser. -/
noncomputable section
namespace GyreHelped.Witness.Rate
open Classical Common
open Finset hiding image
open LowerBounds.Exact (fixedHash)
open Gyre.Online (cOf muOf)
open Common.Regularity (fine)
open scoped BigOperators

variable (H : Bytes → Out)
/-- The chance that one attempt on `μ` passes, under the matrix `A` and the key `s`, after the opened value `D`. -/
def passRate (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : ℝ :=
  Env.closed.Pr ((fun r => r.2.isSome = true) <$> attempt (fixedHash H) A s d mu)
/-- The load of hints on `μ`: the mean sum of the squares of `c t₀` over uniform high bits `w₁`, over `7.4 · 10^11`, and at most 1. For a
uniform `t₀` apart from the challenge the mean sum is about `4.2 · 10^11`. -/
def load (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  min 1 ((𝔼 w1 : Vec 6 (ZMod 16), ((∑ k, scale (cOf H mu w1) (low t) k ^ 2 : ℤ) : ℝ)) / 740000000000)
/-- The mean of a value in `[0, 1]` over a uniform seed and a key with the distribution of FIPS 204. -/
def overKeys (f : Rho → Pair → ℝ) : ℝ := 𝔼 rho, (mean Stock.key fun s => .ofReal (f rho s)).toReal

variable (E : Rho → Mat) (msg : Bytes)
/-- `μ` of the message under the key `s` and the seed. -/
abbrev muAt (rho : Rho) (s : Pair) : Bytes := muOf H (.of (rho, E rho) (image (E rho) s)) msg
/-- The rate of one attempt on the message under a fresh key, after the worst opened value `D` for that key. -/
def worstRate : ℝ := overKeys fun rho s => ⨅ d, passRate H (E rho) s d (muAt H E msg rho s)
/-- The mean load on the message over a fresh key. -/
def meanLoad : ℝ := overKeys fun rho s => load H (image (E rho) s) (muAt H E msg rho s)
/-- The term for the matrix, as the bounds on forgery have it for each attempt. -/
def matrixTerm : ℝ := 𝔼 rho, min 1 (7 / 4 * fine (E rho))

/-- **An attempt passes often**, for every hash, matrix, short key, `D` and `μ`. -/
def Often : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  (1 - load H (image A s) mu) / 8 - 7 / 2 * fine A ≤ passRate H A s d mu
/-- **Under a fresh key**, for every hash, ExpandA and message. The mean load and the term for the matrix are premises. -/
def Floor : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (msg : Bytes),
  (1 - meanLoad H E msg) / 8 - 2 * matrixTerm E ≤ worstRate H E msg
/-- **A uniform table for ExpandA**, drawn apart from the hash and the message: the mean load is at most `0.575`, and the rate is at
least `0.053`, in the mean over the table. -/
def Table : Prop := ∀ (H : Bytes → Out) (msg : Bytes),
  (𝔼 E, meanLoad H E msg) ≤ 0.575 ∧ 0.053 ≤ 𝔼 E, worstRate H E msg
/-- The premise of the numbers below on the hash, ExpandA and the message: the mean load is at most `3/5`, and the term for the matrix
at most `2^-100`. -/
def Regular : Prop := meanLoad H E msg ≤ 3 / 5 ∧ matrixTerm E ≤ 1 / 2 ^ 100
/-- **The premise can be met**: for every hash and message, by some ExpandA. -/
def Met : Prop := ∀ (H : Bytes → Out) (msg : Bytes), ∃ E, Regular H E msg
end GyreHelped.Witness.Rate
