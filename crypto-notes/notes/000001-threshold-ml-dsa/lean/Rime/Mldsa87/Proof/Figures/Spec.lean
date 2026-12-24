import Rime.Mldsa87.Model.StampedRows
import Rime.Mldsa87.Proof.Dealt
import Rime.Mldsa87.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Forge
/-! # The stamped form: figures as formulas, and facts on laws

The figures of a row that the bound reads, the test Fine on a row, which reads integers alone, and the facts on
Gaussians, cosets and the accept test that hold at each row that passes it. -/
open Common Rime.Lemmas.GaussianHints Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Mldsa87
open Real Finset Shared.Games
open scoped ENNReal
namespace Constants
/-- The smoothing error on the cosets of a core. -/
def eps : ℝ := 2 ^ (-110 : ℤ)
/-- (1 + ε) / (1 - ε). -/
def ratio (ε : ℝ) : ℝ := (1 + ε) / (1 - ε)
def ec : ℝ := ratio eps
def d0 : ℝ := 2 ^ (-58 : ℤ)
/-- A bound on the chance that a uniform matrix is not good in the sense of Constants.Good. -/
def deltaA : ℝ := 2 ^ (-290 : ℤ)
/-- A bound on the chance that a draw of one vector fails. -/
def void : ℝ := 2 ^ (-119 : ℤ)
/-- The loss of the sampler for one vector: its moment of order 16,384 against the exact law is at most exp (16,383
vector). -/
def vector : ℝ := 3840 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)
/-- The factor of one sum of two wide Gaussians. -/
def conv : ℝ := exp (2 ^ (-990 : ℤ))
/-- The sampler takes these variances. -/
def Fits (v₁ v₂ : ℕ × ℕ) : Prop :=
  3057 + 28 * (ladder v₁.1 v₁.2).sum + 32 * (ladder v₂.1 v₂.2).sum ≤ 7616 ∧
  (0 < v₁.2 ∧ v₁.2 ≤ 4 * v₁.1 ∧ v₁.1 ≤ 496 * 4 ^ 12 * v₁.2) ∧ 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 10 * v₂.2
def FitsDist : PieceDist → Prop | .gauss a b => Fits (a, 256) (b, 256) | .uniform => True
end Constants
open Rime.Mldsa87.Constants

namespace Row
variable (ρ : Row)
/-- The constant M of rejection, from the field lnMZ = Z ln M. -/
def M : ℝ := exp (ρ.lnMZ / ρ.Z)
def ω : ℝ := 941 / √ρ.V
/-- The bound that the key check gives on the length of c s for a party's share s, in the metric of a core. -/
def bmax : ℝ := √(2 * ((ρ.off + 1) / 2 ^ 20 * ρ.nom) / ρ.Z)
def dbar : ℝ := dBar eps ρ.ω ρ.M d0 ρ.bmax
/-- The charge of a flag at the order a: its moment against a coin of chance 1/M is at most 1 + fF. -/
def fF (a : ℝ) : ℝ := Lemmas.GaussianHints.fF eps ρ.ω a ρ.M d0 ρ.bmax
/-- The charge of a release at the order a: the moment of an accepted core against its ideal law is at most 1 + fR. -/
def fR (a : ℝ) : ℝ := Lemmas.GaussianHints.fR eps ρ.ω a ρ.M d0 ρ.bmax
/-- The largest number of honest signers, when l parties are corrupt. -/
def honest (l : ℕ) : ℕ := min ρ.t (ρ.n - l)
/-- The largest h / M^h over the numbers h of honest signers. -/
def gamma (l : ℕ) : ℝ := ⨆ h : Finset.Icc (ρ.t - l) (ρ.honest l), (h : ℝ) / ρ.M ^ (h : ℕ)
/-- The loss Λ of ideal rejection at the order a, for Qs sessions and l corrupt parties. -/
def loss (l Qs : ℕ) (a : ℝ) : ℝ := let h := ρ.honest l
  Qs * ρ.K * (ρ.gamma l * ec ^ (a * h) * exp (h * ρ.fR a) * ρ.fR a + h * ρ.fF a)
/-- The loss of the sampler, for Qt commitments and one piece. -/
def lossS (Qt : ℕ) : ℝ := (Qt * ρ.slots + 1 : ℕ) * vector
/-- 1/M on the grid of 2^-128, rounded down. -/
def rate : ℝ := ⌊2 ^ 128 / ρ.M⌋₊ / 2 ^ 128

/-- The ranges of sizes and counters. -/
def Sizes : Prop := 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 ∧ 1 ≤ ρ.K ∧ ρ.K ≤ 256 ∧ 1 ≤ ρ.m ∧ ρ.m ≤ 256 ∧ ρ.nu ≤ 13 ∧ ρ.wb ≤ 32 ∧
  1 ≤ ρ.eb ∧ ρ.eb ≤ 32
/-- What ideal rejection asks of V, Z, ln M and the bound of the key check. -/
def Rejects : Prop := 46000000 ≤ ρ.V ∧ 2 ^ 30 ≤ ρ.Z ∧ ρ.Z ≤ 2 ^ 46 ∧ ρ.lnMZ ≤ ρ.Z ∧ ρ.Z ≤ 128 * ρ.lnMZ ∧
  128 * ((ρ.off + 1) * ρ.nom) ≤ 2 ^ 20 * ρ.Z
/-- What the key check asks, and a bound of 2^58 on the integer of the accept test at the sampler's values. -/
def Checks : Prop := 0 < ρ.nom ∧ ρ.nom ≤ 2 ^ 60 ∧ 0 < ρ.filt ∧ ρ.filt ≤ 2 ^ 17 ∧ ρ.off ≤ 2 ^ 23 ∧
  let w : ℤ := 60 * 2 ^ ρ.nb
  2 * ρ.L * (1792 * (bound (32 * ρ.V) 1 * w) + 8 * (2048 * (bound ρ.V 1 * w))) +
    (1792 * (w * w) + 2 * (2048 * (w * w))) + ρ.lnMZ < 2 ^ 58
/-- The sampler takes the variances of pieces, cores, free parts and columns. -/
def Draws : Prop := FitsDist ρ.dist ∧ Fits (32 * ρ.V, 1) (ρ.V, 1) ∧ Fits (ρ.vx1, 1) (ρ.vx2, 1) ∧
  Fits (ρ.vc1, 1) (ρ.vc2, 1) ∧ 72 ≤ ρ.vx1 ∧ 72 ≤ ρ.vx2
/-- The ranges that Narrow asks. -/
def Narrows : Prop := 0 < ρ.lam ∧ ρ.lam < 2 ^ 19 ∧ ∀ b ∈ ρ.bases, b % 2 = 1 ∧ 3 ≤ b ∧ max ρ.K ρ.m * (b - 1) ^ 2 ≤ 2 ^ 19
/-- The test on a row. It does not read the fields hidden and most. -/
def Fine : Prop := ρ.Sizes ∧ ρ.Rejects ∧ ρ.Checks ∧ ρ.Draws ∧ ρ.Narrows
end Row

namespace Constants
/-- What holds of a row at the order a: signs, weights, the sampler's laws, the cut of the accept test, one step of ideal
rejection on each coset, and the grid of coins. -/
structure Holds (ρ : Row) (a : ℝ) : Prop where
  signs : 1 < ρ.M ∧ ρ.M ≤ 3 ∧ 0 ≤ ρ.fF a ∧ 0 ≤ ρ.fR a
  weights : (∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) ∧ (ρ.L : Fq) ≠ 0
  slot : ∀ j, (unif Strings).map (ρ.draw j) none ≤ .ofReal void ∧
    moment 16384 (sampLaw ((ρ.width j).1, 1) ((ρ.width j).2, 1)) (gaussAt √(ρ.width j).1 √(ρ.width j).2 0) ≤
      .ofReal (exp (16383 * vector))
  piece : (unif Strings).map ρ.dist.draw none ≤ .ofReal void ∧
    moment 16384 ρ.dist.given ρ.dist.exact ≤ .ofReal (exp (16383 * vector))
  cut : ∀ N, keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N → ∀ c, admissible ρ.filt c →
    ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u, acceptCut ρ.Z ρ.L ρ.lnMZ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u
  step : ∀ N, keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N → ∀ c, admissible ρ.filt c → ∀ A, Good A → ∀ w,
    let x := onCoset A (wide 1 ρ.V 0) w; let k := flagLaw ρ.Z ρ.L ρ.lnMZ c N
    moment a (x.bind k) (coin (1 / ρ.M)) ≤ .ofReal (1 + ρ.fF a) ∧ x.bind k true ≠ 0 ∧ x.bind k true ≤ .ofReal (ec / ρ.M) ∧
    moment a (after x k (· = true)) (onCoset A (wide 1 ρ.V (centre ρ.L c N)) w) ≤ .ofReal (1 + ρ.fR a)
  grid : 0 < ρ.rate ∧ ρ.rate < 1 ∧ Within (.ofReal (1 + 2 ^ (-120 : ℤ))) (coin (1 / ρ.M)) (coin ρ.rate)
/-- Each row that passes Fine meets Holds at each order from 2 on. -/
def Rows : Prop := ∀ ρ : Row, ρ.Fine → ∀ a, 2 ≤ a → Holds ρ a

/-- A uniform matrix is good but for the chance deltaA. -/
def FewBad : Prop := chance (unif Mat) (¬ Good ·) ≤ .ofReal deltaA
/-- A bound on the moment of one mask against the uniform law, at each order from 2 to 2^40. -/
def Masks : Prop := ∀ b : ℕ, 2 ≤ b → b ≤ 2 ^ 40 → moment b maskLaw (unif _) ≤ .ofReal (exp (1792 * b ^ 2 / 2 ^ 116))
def Each (P : (A : Mat) → (s₁ s₂ : ℝ) → (e : ℝ≥0∞) → Prop) : Prop :=
  ∀ A s₁ s₂ ε, Smooth s₁ s₂ ε A → 0 < s₁ → 0 < s₂ → 0 ≤ ε → ε < 1 → P A s₁ s₂ (.ofReal (ratio ε))
/-- Under a smooth matrix, the image of a Gaussian of larger variances is near uniform. -/
def Flat : Prop := Each fun A s₁ s₂ e => ∀ u₁ u₂ m, s₁ ^ 2 ≤ u₁ → s₂ ^ 2 ≤ u₂ →
  Within e ((gaussAt √u₁ √u₂ m).map (image A)) (unif _)
/-- A Gaussian whose image lies in Y is near the same Gaussian on a coset drawn uniformly from Y. -/
def Cell : Prop := Each fun A s₁ s₂ e => ∀ u₁ u₂ m, s₁ ^ 2 ≤ u₁ → s₂ ^ 2 ≤ u₂ → ∀ (Y : Finset (Vec 8 Fq)) (h : Y.Nonempty),
  Within e (given (gaussAt √u₁ √u₂ m) (image A · ∈ Y)) ((PMF.uniformOfFinset Y h).bind (onCoset A (gaussAt √u₁ √u₂ m)))
/-- For a core and a free part whose sum has its image in Y, the image may be drawn first, then the free part, and the
core last. -/
def Images : Prop := Each fun A s₁ s₂ e => ∀ u₁ u₂ m, s₁ ^ 2 ≤ u₁ → s₂ ^ 2 ≤ u₂ → ∀ (G : PMF Pair) (Y : Finset (Vec 8 Fq))
  (h : Y.Nonempty), let X := gaussAt √u₁ √u₂ m
  Within e (given (X.bind fun x => G.map (x, ·)) fun z => image A (z.1 + z.2) ∈ Y)
    ((PMF.uniformOfFinset Y h).bind fun w => G.bind fun g => (onCoset A X (w - image A g)).map (·, g))
/-- The sum of two Gaussians with variances of at least 72 is near one Gaussian. -/
def Conv : Prop := ∀ u₁ u₂ v₁ v₂ m m', 72 ≤ u₁ → 72 ≤ u₂ → 72 ≤ v₁ → 72 ≤ v₂ → Within (.ofReal conv)
  ((gaussAt √u₁ √u₂ m).bind fun x => (gaussAt √v₁ √v₂ m').map (x + ·)) (gaussAt √(u₁ + v₁) √(u₂ + v₂) (m + m'))
/-- With the free part drawn first and the core on the coset that it leaves, their sum is near one Gaussian on the coset. -/
def Mixed : Prop := Each fun A s₁ s₂ e => ∀ u₁ u₂ v₁ v₂ m m' w, s₁ ^ 2 ≤ u₁ → s₂ ^ 2 ≤ u₂ → 72 ≤ u₁ → 72 ≤ u₂ → 72 ≤ v₁ →
  72 ≤ v₂ → Within (e * .ofReal conv ^ 2)
    ((gaussAt √v₁ √v₂ m').bind fun g => (onCoset A (gaussAt √u₁ √u₂ m) (w - image A g)).map (· + g))
    (onCoset A (gaussAt √(u₁ + v₁) √(u₂ + v₂) (m + m')) w)
/-- A sum of Gaussians on cosets is near one Gaussian on the sum of the cosets. -/
def Peel : Prop := Each fun A s₁ s₂ e => ∀ u₁ u₂, 2 * s₁ ^ 2 ≤ u₁ → 2 * s₂ ^ 2 ≤ u₂ → ∀ h : ℕ, 1 ≤ h →
  ∀ (m : Fin h → RealPair) (w : Fin h → Vec 8 Fq),
  Within (e ^ h) ((each h fun i => onCoset A (gaussAt √u₁ √u₂ (m i)) (w i)).map fun r => ∑ i, r i)
    (onCoset A (gaussAt √(h * u₁) √(h * u₂) (∑ i, m i)) (∑ i, w i))
/-- An integer shift of the centre moves the coset. -/
def Moved : Prop := ∀ A s₁ s₂ (m : RealPair) (v : Pair) w, 0 < s₁ → 0 < s₂ →
  onCoset A (gaussAt s₁ s₂ (fun i => m.1 i - v.1 i, fun i => m.2 i - v.2 i)) w =
    (onCoset A (gaussAt s₁ s₂ m) (w + image A v)).map (· - v)
/-- The facts together. -/
def Claims : Prop := Rows ∧ FewBad ∧ Masks ∧ Flat ∧ Cell ∧ Images ∧ Conv ∧ Mixed ∧ Peel ∧ Moved
end Constants
end Rime.Mldsa87
