import Moulin.Statement.Correct
import Moulin.Statement.Dither
import Common.Tools.Mean
/-! # How often a response is too long

An attempt shows the response `z = y + o + c s₁`, where `y` is the lifted nonce (`Correct.Nonce`): for `n` parties that lift, it lies within
`(n + 1)/2`, the sum of their dithers over `P` and `|x|/(2 g P)` of `x/(2 g)` in each coefficient. The verifier asks `|z| < γ₁ - β`.
The claims bound the chance that a coefficient of the first part of a uniform block's nonce, with an independent dither, reaches a
bound `T`. The dither grows with the number of parties that lift, so each figure names its dither.

Once its seven bits are fixed, a source value is a sum of fourteen independent signs, and each coordinate of a block is a signed
sum of 11,264 independent source values. So its generating function is at most a power of a mixture of normal ones, one for each
number of set bits. Chernoff's bound and a union over the 1,280 coefficients give the tail.

Scope. All parties that lift are honest. The figures are for the small row (`Size.small.row`, with the scale 5 and the chain
`(20, 715 * 2 ^ 44)`) and the standard key; none covers the large row, where this bound is void from about 112 parties on. The event reads the nonce and the dithers alone, before the rejection test, so it bounds the chance that an
attempt passes and is too long. `Join` carries it to the verifier's bound for given vectors, and `Lifted` to lifted shares; no claim here speaks of
a run of a protocol. An attempt is lost far more often by its hints (about 1.5% of accepted attempts at three signers, computed), which no claim bounds. -/
noncomputable section
namespace Moulin.Live
open Common Finset
open scoped ENNReal

/-- The coefficient of sign `k` in a source value once `n` bits are set. -/
def coef (n : ℕ) (k : Fin 14) : ℝ := ((weightA k : ℝ) + n * weightB k) / 2
/-- The variance of a source value once `n` bits are set. -/
def spreadAt (n : ℕ) : ℝ := ∑ k, coef n k ^ 2
/-- The mean over the seven bits of `exp(l² V(n)/2)`: a bound on the generating function of a source value at `l`. -/
def sourceBound (l : ℝ) : ℝ := (∑ n ∈ range 8, (Nat.choose 7 n : ℝ) * Real.exp (l ^ 2 * spreadAt n / 2)) / 128
/-- The generating function of a source value at `l`. -/
def sourceMgf (l : ℝ) : ℝ := (∑ ω : Source, Real.exp (l * ω.value)) / 2 ^ 21
/-- The generating function of one coordinate of a block at `l`. -/
def mixedMgf (g : Fin 11264) (l : ℝ) : ℝ := (∑ β : Block, Real.exp (l * β.mixed g)) / Fintype.card Block

/-- **A source value.** -/
def SourceMgf : Prop := ∀ l, sourceMgf l ≤ sourceBound l
/-- **A coordinate of a block.** -/
def MixedMgf : Prop := ∀ g l, mixedMgf g l ≤ sourceBound l ^ 11264

/-! ## One exact Gaussian dither -/
/-- What coefficient `k` of a response can reach, from the nonce `x` and the dither `d` of that coefficient: the nonce over
`2 g` with its rest `|x|/(2 g P)`, the dither over `P`, and a slack for roundings, the offset and `c s₁`. -/
def reach (g : ℕ) (slack : ℝ) (x d : ℤ) : ℝ := |(x : ℝ)| * (1 + 1 / P) / (2 * g) + |(d : ℝ)| / P + slack
/-- A uniform block with a discrete Gaussian dither of deviation `s` in each coefficient of the first part. -/
def drawn (s : ℝ) : PMF (Block × Vec 5 ℤ) := do
  let β ← unif Block; let d ← each (5 * 256) fun _ => gauss s; pure (β, d)
/-- The chance that some coefficient of the first part of attempt `j` reaches `T`. -/
def longChance (g : ℕ) (s slack T : ℝ) (j : Fin 4) : ℝ≥0∞ :=
  mean (drawn s) fun b => ind (∃ k, T ≤ reach g slack ((b.1.nonce j).1 k) (b.2 k))
/-- Chernoff's bound at `μ`, with the union over the 1,280 coefficients and the four signs. -/
def tailBound (g : ℕ) (s slack T μ : ℝ) : ℝ :=
  5120 * Real.exp (-(μ * (T - slack))) * sourceBound (μ * (1 + 1 / P) / (2 * g)) ^ 11264 * Real.exp (μ ^ 2 * s ^ 2 / (2 * P ^ 2))
/-- **The tail.** For every `μ ≥ 0`. -/
def LongTail : Prop := ∀ (g : ℕ) (s slack T μ : ℝ) (j : Fin 4), 0 < g → 0 < s → 0 ≤ μ →
  longChance g s slack T j ≤ .ofReal (tailBound g s slack T μ)
/-- **The figure for one lifting party** in the small row, with an exact Gaussian dither of its chain's deviation, the slack of two
roundings, an offset and `|c s₁| ≤ 196`, and the bound `γ₁ - β = 524,092`: at most `2^-27`. -/
def Figure : Prop := ∀ j, longChance 5 (Dither.deviation (20, 715 * 2 ^ 44)) 198 524092 j ≤ .ofReal (1 / 2 ^ 27)
/-! ## Any dither with a variance proxy -/
/-- A uniform block with dithers drawn from `D`, independent of the block. -/
def drawnWith (D : PMF (Vec 5 ℤ)) : PMF (Block × Vec 5 ℤ) := do
  let β ← unif Block; let d ← D; pure (β, d)
/-- Each coefficient of a dither from `D` has the variance proxy `S²`. -/
def Proxied (D : PMF (Vec 5 ℤ)) (S : ℝ) : Prop :=
  ∀ k (l : ℝ), mean D (fun d => .ofReal (Real.exp (l * d k))) ≤ .ofReal (Real.exp (S ^ 2 * l ^ 2 / 2))
/-- The chance that some coefficient of the first part of attempt `j` reaches `T`, with dithers from `D`. -/
def longChanceWith (g : ℕ) (D : PMF (Vec 5 ℤ)) (slack T : ℝ) (j : Fin 4) : ℝ≥0∞ :=
  mean (drawnWith D) fun b => ind (∃ k, T ≤ reach g slack ((b.1.nonce j).1 k) (b.2 k))
/-- **The tail** for any dither whose coefficients have the proxy `S²`. -/
def LongTailWith : Prop := ∀ (g : ℕ) (D : PMF (Vec 5 ℤ)) (S slack T μ : ℝ) (j : Fin 4), 0 < g → 0 ≤ μ → Proxied D S →
  longChanceWith g D slack T j ≤ .ofReal (tailBound g S slack T μ)
/-- **The figure** for the small row, any slack up to 262 and any dither whose proxy is at most `(16,210 P)²`. That is 2.01 times the
variance of the row's chain (`11,432 P`), which covers two parties with this chain, or the rounding parties of majority Moulin. -/
def FigureWith : Prop := ∀ (D : PMF (Vec 5 ℤ)) (S slack : ℝ) (j : Fin 4), 0 ≤ S → S ≤ 16210 * P → slack ≤ 262 → Proxied D S →
  longChanceWith 5 D slack 524092 j ≤ .ofReal (1 / 2 ^ 27)
/-! ## The parties' own dithers -/
/-- The sum of the first parts of the dithers of `n` parties, each drawn by the sampler from the chain `d`. -/
def summed (n : ℕ) (d : ℕ × ℕ) : PMF (Vec 5 ℤ) := (fun v => ∑ i, v i) <$> each n fun _ => each (5 * 256) fun _ => Sampler.wide d
/-- **The sampler.** The sum has the proxy `n` times the chain's variance, up to the factor of one draw from the table. -/
def SampledProxy : Prop := ∀ n d, Proxied (summed n d) (√(n * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation d)
/-- **The figure for n lifting parties** of the small row, each with the row's chain, as in unaided Moulin: at most `2^-16` up to 17
parties and `2^-7` up to 40. -/
def FigureSummed : Prop := ∀ (n : ℕ) (j : Fin 4), let x := longChanceWith 5 (summed n (20, 715 * 2 ^ 44)) ((n + 1) / 2 + 197) 524092 j
  (n ≤ 17 → x ≤ .ofReal (1 / 2 ^ 16)) ∧ (n ≤ 40 → x ≤ .ofReal (1 / 2 ^ 7))
/-- **The join.** Let `y` lie near `x/(2 g)` as `Correct.Nonce` gives it for `n` lifting parties with summed dithers `d`,
let the offset `o` be one unit at most and `c s₁` at most 196. If no coefficient's reach, with the slack of `(n + 1)/2` roundings
and 197 more, gets to 524,092, then `y + o + c s₁` meets the verifier's bound. -/
def Join : Prop := ∀ (g n : ℕ) (x y d o cs : Vec 5 ℤ), 0 < g →
  (∀ k, |(y k : ℝ) - x k / (2 * g)| ≤ (n + 1) / 2 + |(d k : ℝ)| / P + |(x k : ℝ)| / (2 * g * P)) →
  (∀ k, |o k| ≤ 1) → size cs ≤ 196 → (∀ k, reach g ((n + 1) / 2 + 197) (x k) (d k) < 524092) →
  size (centred (modq (y + o + cs))) < 524092
/-- **Lifted shares.** Let up to 40 parties lift any sharing of the block's nonce, each with a dither from the sampler. The offset
and `c s₁` may depend on the block and on all dithers. The response fails the verifier's bound with chance at most `2^-7`. -/
def Lifted : Prop := ∀ (n : ℕ) (j : Fin 4) (X : Block → Fin n → Vec 5 Fp) (X₀ : Block → Vec 5 Fp) (o cs : Block → (Fin n → Vec 5 ℤ) → Vec 5 ℤ),
  n ≤ 40 → (∀ β k, ∑ i, X β i k + X₀ β k = (((β.nonce j).1 k : ℤ) : Fp)) → (∀ β e k, |o β e k| ≤ 1) → (∀ β e, size (cs β e) ≤ 196) →
  mean (unif Block) (fun β => mean (each n fun _ => each (5 * 256) fun _ => Sampler.wide Size.small.row.d₁) fun e =>
    ind (¬ size (centred (∑ i, liftVec Size.small.lift₁ (X β i) (e i) + liftVec Size.small.lift₁ (X₀ β) 0 + modq (o β e) +
      modq (cs β e))) < 524288 - 196)) ≤ .ofReal (1 / 2 ^ 7)
end Moulin.Live
