import Common.Dist
/-! # The Gaussian samplers

A party draws a narrow Gaussian value by scanning a table, and forms wider values as weighted sums of such draws. These
are the exact distributions of the samplers on uniform bytes. Proofs pay the factor by which they can exceed the
normal density at a point, which `Dither.SamplerFactor` bounds for the dithers. -/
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
/-- The chain of weights: `w_1 = 1`, `w_2 = 6` and `w_(k+1) = 7 w_k - w_(k-1)`. -/
def w : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 7 * w (k + 1) - w k
/-- The weights `w_1` to `w_i`, and then the weight `last` unless it is 0. -/
def weights (i last : ℕ) : List ℕ := (List.range' 1 i).map w ++ if last = 0 then [] else [last]
/-- The sum of independent draws from `p` times the weights. -/
def value (p : PMF ℤ) (ws : List ℕ) : PMF ℤ :=
  ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) (pure 0)
/-- The deviation that the weights give: `s` times their norm. -/
def spread (s : ℝ) (ws : List ℕ) : ℝ := s * √(ws.map fun k : ℕ => (k : ℝ) ^ 2).sum
/-- The wide distribution of the chain `d = (i, last)`, from draws of deviation 13.2. -/
def wide (d : ℕ × ℕ) : PMF ℤ := value (draw 13.2 155 16) (weights d.1 d.2)
end Moulin.Sampler
