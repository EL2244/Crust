import Ml87.Common.MLDSA
-- A copy of `ShortLived.Ledger` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The ledger of a short-lived key

A signer that opens its responses with no rejection shows, with each challenge `c`, a noisy copy of `c s`. In the basis of
the complex roots `ζ_j = exp(iπ(2j + 1)/256)` of `X^256 + 1`, multiplication by `c` is diagonal, so the copy tells the
most at the roots where `|c(ζ_j)|` is large. The ledger charges each challenge an upper bound of `2^32 |c(ζ_j)|²` at each
of the 128 roots, computed in integers from a table of cosines, and a signer answers only while the charges fit a budget.
-/
noncomputable section
namespace ShortLived
open Common Classical Finset Function

/-- The table of cosines that parties share: entry `k` is `round(2^16 cos(π k/256))` for `k ≤ 128` (`ChargeBounds` rests on
this). -/
def cosines : List ℤ := [
  65536, 65531, 65516, 65492, 65457, 65413, 65358, 65294, 65220, 65137, 65043, 64940, 64827, 64704, 64571,
  64429, 64277, 64115, 63944, 63763, 63572, 63372, 63162, 62943, 62714, 62476, 62228, 61971, 61705, 61429,
  61145, 60851, 60547, 60235, 59914, 59583, 59244, 58896, 58538, 58172, 57798, 57414, 57022, 56621, 56212,
  55794, 55368, 54934, 54491, 54040, 53581, 53114, 52639, 52156, 51665, 51166, 50660, 50146, 49624, 49095,
  48559, 48015, 47464, 46906, 46341, 45769, 45190, 44604, 44011, 43412, 42806, 42194, 41576, 40951, 40320,
  39683, 39040, 38391, 37736, 37076, 36410, 35738, 35062, 34380, 33692, 33000, 32303, 31600, 30893, 30182,
  29466, 28745, 28020, 27291, 26558, 25821, 25080, 24335, 23586, 22834, 22078, 21320, 20557, 19792, 19024,
  18253, 17479, 16703, 15924, 15143, 14359, 13573, 12785, 11996, 11204, 10411, 9616, 8820, 8022, 7224, 6424,
  5623, 4821, 4019, 3216, 2412, 1608, 804, 0]
/-- `2^16 cos(π k/256)` from the table, by the symmetries of the cosine. The index is read modulo 512. -/
def cosTab (k : ℕ) : ℤ :=
  let r := k % 512; let m := if 256 < r then 512 - r else r
  if 128 < m then -cosines.getD (256 - m) 0 else cosines.getD m 0
/-- `2^16` times the real part of `c(ζ_j)`, for `ζ_j = exp(iπ(2j + 1)/256)`, up to the table's rounding. -/
def re (c : Fin 256 → ℤ) (j : Fin 128) : ℤ := ∑ k : Fin 256, c k * cosTab (k * (2 * j + 1))
/-- The same for the imaginary part, since `cos(x + 3π/2) = sin x`. -/
def im (c : Fin 256 → ℤ) (j : Fin 128) : ℤ := ∑ k : Fin 256, c k * cosTab (k * (2 * j + 1) + 384)
/-- The charge of the challenge `c` at root `j`: at least `2^32 |c(ζ_j)|²` for a challenge of 60 signs. -/
def charge (c : Fin 256 → ℤ) (j : Fin 128) : ℕ := ((re c j).natAbs + 31) ^ 2 + ((im c j).natAbs + 31) ^ 2
/-- The challenges fit the budget `B` at every root. -/
def Fits (B : ℕ) (cs : List (Fin 256 → ℤ)) : Prop := ∀ j, (cs.map (charge · j)).sum ≤ B * 2 ^ 32
/-- A bound on the charge of a challenge of 60 signs at a root; an unknown challenge is charged this much. -/
def worst : ℕ := 3602 * 2 ^ 32

/-- The value of the polynomial `c` at the root `ζ_j`. -/
def atRoot (c : Fin 256 → ℤ) (j : Fin 128) : ℂ :=
  ∑ k : Fin 256, (c k : ℂ) * Complex.exp (Real.pi * Complex.I * (k * (2 * j + 1) : ℕ) / 256)
/-- For every challenge that SampleInBall gives, the charge at each root lies between `2^32 |c(ζ_j)|²` and `worst`. -/
def ChargeBounds : Prop := ∀ (o : Out) (j : Fin 128),
  (2 : ℝ) ^ 32 * Complex.normSq (atRoot (sampleInBall o) j) ≤ charge (sampleInBall o) j ∧ charge (sampleInBall o) j ≤ worst
/-- The charge of the zero polynomial is the least charge. -/
def ChargeZero : Prop := ∀ (c : Fin 256 → ℤ) j, charge 0 j ≤ charge c j
end ShortLived
