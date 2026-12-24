import Moulin.Live.Statement
import Moulin.Statement.Test
import Moulin.Proof.Live.ChallengeTail
/-! # How often the gap of an honest attempt is too wide, and how often no challenge passes

The verifier meets the commitment moved by the gap y' + c s₂ - c t₀, where y' is the second part of the nonce modulo q.
The claims on correctness take this gap within 261,118 in each coefficient in majority Moulin, and within 228,350 in unaided
Moulin. By the lift, y' lies near x/(2 g) for
the second part x of a block's nonce, within the summed dithers over P and a slack for roundings. The pick takes one of 16
challenges, each from a fresh answer of the hash, so the claims cover all 16 at once. Nothing here is conditioned on the
rejection test. The dithers enter by a variance proxy for each coefficient. The number of
hints and the step to a run of a protocol are not treated. -/
noncomputable section
namespace Moulin.Live
open Common Finset
open scoped ENNReal

/-- What a coefficient of the gap can reach, from the nonce x, the dither d and the coefficient L of c (s₂ - t₀). -/
def gapReach (g : ℕ) (slack : ℝ) (x d L : ℤ) : ℝ := |(x : ℝ) / (2 * g) + L| + |(x : ℝ)| / (2 * g * P) + |(d : ℝ)| / P + slack
/-- Some coefficient of the gap of attempt j reaches T, for the block β, the dithers d, the challenge c and u = s₂ - t₀. -/
def Wide (g : ℕ) (slack T : ℝ) (u : Vec 6 ℤ) (j : Fin 4) (β : Block) (d : Vec 6 ℤ) (c : Poly) : Prop :=
  ∃ k, T ≤ gapReach g slack ((β.nonce j).2 k) (d k) (scale c u k)
/-- Each coefficient of a dither of the second part has the variance proxy S². -/
def ProxiedSecond (D : PMF (Vec 6 ℤ)) (S : ℝ) : Prop :=
  ∀ k (l : ℝ), mean D (fun d => .ofReal (Real.exp (l * d k))) ≤ .ofReal (Real.exp (S ^ 2 * l ^ 2 / 2))
/-- The sum of the second parts of the dithers of n parties, each drawn by the sampler from the chain d. -/
def summedSecond (n : ℕ) (d : ℕ × ℕ) : PMF (Vec 6 ℤ) := (fun v => ∑ i, v i) <$> each n fun _ => each (6 * 256) fun _ => Sampler.wide d
/-- **The sampler.** The sum has the proxy n times the chain's variance, up to the factor of one draw from the table. -/
def SampledProxySecond : Prop := ∀ n d, ProxiedSecond (summedSecond n d) (√(n * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation d)
/-- A uniform block, dithers from D and a draw from C, all independent. -/
def gapDrawn {γ : Type} (D : PMF (Vec 6 ℤ)) (C : PMF γ) : PMF (Block × Vec 6 ℤ × γ) := do
  let β ← unif Block; let d ← D; let c ← C; pure (β, d, c)
/-- The 16 fresh answers of the hash from which the pick takes its challenge. -/
def answers : PMF (Fin 16 → Out) := each 16 fun _ => unif Out
/-- The chance of a wide gap under a uniform challenge of weight 49. -/
def gapChance (g : ℕ) (D : PMF (Vec 6 ℤ)) (slack T : ℝ) (u : Vec 6 ℤ) (j : Fin 4) : ℝ≥0∞ :=
  mean (gapDrawn D (unif Chal49)) fun z => ind (Wide g slack T u j z.1 z.2.1 z.2.2.1)
/-- The chance of a wide gap under any of the 16 challenges of the pick. -/
def gapChancePicked (g : ℕ) (D : PMF (Vec 6 ℤ)) (slack T : ℝ) (u : Vec 6 ℤ) (j : Fin 4) : ℝ≥0∞ :=
  mean (gapDrawn D answers) fun z => ind (∃ i, Wide g slack T u j z.1 z.2.1 (sampleInBall (z.2.2 i)))
/-- Chernoff's bound at μ, with the union over the 1,536 coefficients and eight choices of signs. -/
def gapBound (g : ℕ) (S slack T μ M : ℝ) : ℝ :=
  12288 * Real.exp (-(μ * (T - slack))) * (sourceBound (μ * ((1 + 1 / P) / (2 * g))) ^ 11264 *
    Real.exp (S ^ 2 * (μ / P) ^ 2 / 2) * Real.exp (49 * M ^ 2 * μ ^ 2 / 2))
/-- **The tail.** For each μ ≥ 0, each dither with the proxy S² and each u with coefficients at most M. -/
def GapTail : Prop := ∀ (g : ℕ) (D : PMF (Vec 6 ℤ)) (S slack T μ M : ℝ) (u : Vec 6 ℤ) (j : Fin 4), 0 < g → 0 ≤ μ →
  ProxiedSecond D S → (∀ k, |(u k : ℝ)| ≤ M) → gapChance g D slack T u j ≤ .ofReal (gapBound g S slack T μ M)
/-- **The pick.** The 16 challenges cost a factor of 16, and SampleInBall 2^-400 for each. -/
def GapPicked : Prop := ∀ g D slack T u j, gapChancePicked g D slack T u j ≤ 16 * (gapChance g D slack T u j + 1 / 2 ^ 400)
/-- **The figures at 261,118**, for a slack of at most 100, |s₂ - t₀| ≤ 4,100 and dithers with a proxy of at most (2,600 P)².
The 2 f + 1 narrow dithers of majority Moulin have at most 2.01 times the variance of a full dither, (1,810 P)² in the small row.
That design runs at the small row alone, so no design uses the second figure. -/
def GapFigure : Prop := ∀ (D : PMF (Vec 6 ℤ)) (S slack : ℝ) (u : Vec 6 ℤ) (j : Fin 4), S ^ 2 ≤ (2600 * P) ^ 2 → slack ≤ 100 →
  ProxiedSecond D S → (∀ k, |(u k : ℝ)| ≤ 4100) →
  gapChancePicked Row.small.g₂ D slack 261118 u j ≤ 1 / 2 ^ 25 ∧ gapChancePicked Row.large.g₂ D slack 261118 u j ≤ 1 / 2 ^ 29
/-- **The figures at 228,350**, where each signer adds a full dither. The sum of 40 in the small row has a variance under
(11,450 P)², and that of 128 in the large row under (17,500 P)². -/
def GapFigureUnaided : Prop := ∀ (D : PMF (Vec 6 ℤ)) (S slack : ℝ) (u : Vec 6 ℤ) (j : Fin 4), slack ≤ 100 →
  ProxiedSecond D S → (∀ k, |(u k : ℝ)| ≤ 4100) →
  (S ^ 2 ≤ (11450 * P) ^ 2 → gapChancePicked Row.small.g₂ D slack 228350 u j ≤ 1 / 2 ^ 12) ∧
  (S ^ 2 ≤ (17500 * P) ^ 2 → gapChancePicked Row.large.g₂ D slack 228350 u j ≤ 1 / 2 ^ 10)
/-- **The join.** Let y lie near x/(2 g), as the lift gives it. If no coefficient reaches T, the gap is at most T. -/
def GapJoin : Prop := ∀ (g T : ℕ) (slack : ℝ) (x y d s₂ t₀ : Vec 6 ℤ) (c : Poly),
  (∀ k, |(y k : ℝ) - x k / (2 * g)| ≤ slack + |(d k : ℝ)| / P + |(x k : ℝ)| / (2 * g * P)) →
  (∀ k, gapReach g slack (x k) (d k) (scale c (s₂ - t₀) k) < T) →
  size (centred (modq y + scale c (modq s₂) - scale c (modq t₀))) ≤ T
/-- **No pick.** All 16 challenges fail the filter with chance at most 0.35. The bound rests on Markov's inequality and is far
from the computed chance, about 0.31^16. -/
def NoPick : Prop := mean answers (fun o => ind (∀ i, ¬ Filter (sampleInBall (o i)))) ≤ .ofReal (35 / 100)
end Moulin.Live
