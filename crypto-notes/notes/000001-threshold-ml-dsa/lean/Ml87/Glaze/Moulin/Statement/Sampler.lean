import Ml87.Common.Dist
-- A copy of `Moulin.Statement.Sampler`, cut to what is used here, with no constant changed. The claim comes from `Moulin.Proof.Games.Eng.Spec`.
/-! # The Gaussian samplers of the lattice engine

A party of the engine draws a narrow Gaussian value by scanning a table, and forms wider values as weighted sums of such draws. These are
the exact distributions of the samplers on uniform bytes, the same at both parameter sets. A signer uses them only while it runs the engine.
Its draws in an attempt follow `Game/Statement/Draws` and `Fixed`, and the dealer draws exactly (`Key`, `Seeded`).

`table` and `Dist.built` of `Moulin/Engine/Ring` define the Gaussian draws of the parties as programs, and `Statement/Built` ties these programs to `draw` and `value`. `Laws` bounds the factor
by which a sampler can exceed its discrete Gaussian at a point. A step of the proofs (`Draws` in `Moulin/Proof/Engine/RulesSpec`) multiplies these factors over one run
to at most `exp(2^-75.79)`, which is most of the factor `exp(r 2^-75.77)` that the bounds pay for `r` runs. That factor is 1.0003 at `2^64` runs, `2^27` at
`2^80` and `2^216.6` at `2^83` (computed by code/calc/variants/glaze_87_lean_figures.py).

*Left out:* the streams that give the bytes, timing, and a tie to the code. -/
noncomputable section
namespace Moulin.Sampler
open Classical Common Finset Real

/-! ## One draw from a table of deviation `s`, with `K` entries and `n` bytes a draw -/
def r (s : ℝ) (k : ℕ) : ℝ := exp (-(k : ℝ) ^ 2 / (2 * s ^ 2))
def Z (s : ℝ) (K : ℕ) : ℝ := 1 + 2 * ∑ k ∈ Icc 1 K, r s k
/-- The table: `m_k = floor(256^n r(k)/Z)` and `c_k = m_k + .. + m_K`. -/
def m (s : ℝ) (K n k : ℕ) : ℕ := ⌊256 ^ n * r s k / Z s K⌋₊
def c (s : ℝ) (K n k : ℕ) : ℕ := ∑ j ∈ Icc k K, m s K n j
/-- A draw reads `n` bytes as a little-endian integer, whose lowest bit is the sign and whose other bits are `u`. Its size
is the number of `k` in 1 to `K` with `u < c_k`. -/
def draw (s : ℝ) (K n : ℕ) : PMF ℤ := (fun v : Fin n → Fin 256 =>
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < c s K n k}
  if x % 2 = 1 then -size else size) <$> unif _

/-! ## Wide values -/
/-- The chain of weights: `w_1 = 1`, `w_2 = 6` and `w_(k+1) = 7 w_k - w_(k-1)`. The value `w 0 = 1` starts the recurrence and is no weight. -/
def w : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 7 * w (k + 1) - w k
/-- The weights `w_1` to `w_i`, and then the weight `last` unless it is 0. `Laws` asks for `1 ≤ i` and `last ≤ w (i + 1)`, which the chains of the
engine meet. Outside this range a sum may miss values near its centre. -/
def weights (i last : ℕ) : List ℕ := (List.range' 1 i).map w ++ if last = 0 then [] else [last]
/-- The sum of independent draws from `p` times the weights. -/
def value (p : PMF ℤ) (ws : List ℕ) : PMF ℤ :=
  ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) (pure 0)
/-- The nominal deviation of the sum: `s` times the norm of the weights. -/
def spread (s : ℝ) (ws : List ℕ) : ℝ := s * √(ws.map fun k : ℕ => (k : ℝ) ^ 2).sum
end Moulin.Sampler

/-! ## The claim -/
namespace Shared.Games.Engine
open Common Moulin.Sampler
/-- No value has more than `F` times its mass under the discrete Gaussian of deviation `s`. This is one-sided: a table gives no mass past its end. -/
def Near (p : PMF ℤ) (s F : ℝ) : Prop := ∀ z, p z ≤ .ofReal F * gauss s 0 z
/-- **The samplers lie under their Gaussians.** A draw costs the factor `1 + 2^-100.48` at deviation 4.2 and `1 + 2^-104.04` at 13.2, and each join of two
values costs `1 + 2^-104.61`. -/
def Laws : Prop := Near (draw 4.2 48 16) 4.2 (1 + 2 ^ (-100.48 : ℝ)) ∧ ∀ i last : ℕ, 1 ≤ i → last ≤ w (i + 1) →
  let ws := weights i last
  Near (value (draw 13.2 155 16) ws) (spread 13.2 ws)
    ((1 + 2 ^ (-104.04 : ℝ)) ^ ws.length * (1 + 2 ^ (-104.61 : ℝ)) ^ (ws.length - 1))
end Shared.Games.Engine
