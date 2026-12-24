import Ogive.Statement.Rows
import Rime.Proof.Lemmas.Sampler.Stmt
/-! # The steps to Lemmas 1 and 2 on the integers -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Real
open scoped ENNReal
open Rime (Challenge)
open Rime.Lemmas.Sampler (Blk blk val1 extB PV)
open AllLive (wt shift Filter)
open RimeCapped (sure)

/-- The divergence of one value of Sample, a bound on the size of a pad value, and its deviation ς. -/
def unit : ℝ := 2 ^ (-92.43 : ℝ)
def padMax : ℤ := 2571971852676607035
def ς : ℝ := √(2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84))

/-! ## The program -/
/-- A share that passes has short shifts. -/
def ShortShift : Prop := ∀ (ρ : Row) X o, ρ.Passes X → Filter (sampleInBall o) →
  10 ^ 8 * wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) ≤ 288 * ρ.bnd ^ 2 * (ρ.V - 1183 ^ 2)
def PadSize : Prop := ∀ b d ξ, noise b d = some ξ → |ξ.1| ≤ padMax ∧ |ξ.2.1| ≤ padMax ∧ ξ.2.2 < 2 ^ 64
/-- Lemma 1 (b) on numbers. -/
def TotalNear : Prop := ∀ r ∈ Three.rows, ∀ (P S g₂ : ℤ) (k : ℕ), |P| < 2 ^ 41 → 0 ≤ S → 10 ^ 8 * S ≤ 288 * r.ρ.bnd ^ 2 * (r.ρ.V - 1183 ^ 2) →
  |g₂| ≤ padMax → k < 2 ^ 64 → |r.ρ.total P S g₂ k - r.ρ.exactTotal P S g₂ (k / 2 ^ 64)| < 9
/-- A nonce of the samplers lies inside 32 deviations. -/
def NonceSize : Prop := ∀ ρ ∈ rows, ∀ A x y, ρ.draws.nonce A x = some y →
  (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * ρ.V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * ρ.V

/-! ## The noise -/
/-- One lane on bits of its own. -/
def lane (T : Blk) : PMF ℤ :=
  (fun ω : Fin 256 × Bool × Fin (2 ^ 96) × (Fin T.m.sum → Bool) => val1 T ω.1 ω.2.1 ω.2.2.1 (extB ω.2.2.2)) <$> unif _
def joined (x : Fin 4 → ℤ) : ℤ := x 0 + 2 ^ 14 * x 1 + 2 ^ 28 * x 2 + 2 ^ 42 * x 3
/-- A pad value from four independent values of the law p. -/
def padOf (p : PMF ℤ) : PMF ℤ := joined <$> each 4 fun _ => p
/-- The noise from independent lanes. -/
def freeNoise : PMF Noise := do
  let k ← unif (Fin (2 ^ 64)); let g₂ ← padOf (lane padTable); let g₁ ← padOf (lane padTable); pure (g₁, g₂, k.val)
def noiseLaw : PMF (Option Noise) := uncurry noise <$> unif _
def LaneMass : Prop := ∀ T y, lane T y = .ofReal (PV T y)
def FreeSize : Prop := ∀ g ∈ (padOf (lane padTable)).support, |g| ≤ padMax
/-- The eight values come from lane 0 of eight strings, and a draw fails with a chance of at most 2^-138. -/
def NoiseLe : Prop := noiseLaw none ≤ 1 / 2 ^ 138 ∧ ∀ ξ, noiseLaw (some ξ) ≤ freeNoise ξ
/-- A value at the order 2^15, from the order 2^14 and the bound on the ratio of masses. -/
def PadOrder : Prop := renyi (2 ^ 15) (lane padTable) (gauss √(2 ^ 31)) ≤ .ofReal (exp ((2 ^ 15 - 1) * (2.01 * unit)))
def PadJoin : Prop := RatioLe (.ofReal (1 + 1 / 2 ^ 100)) (padOf (gauss √(2 ^ 31))) (gauss ς)
/-- Two steps of finite order on one variable. -/
def Triangle : Prop := ∀ (β : Type) (p p' p'' : PMF β) (a : ℝ), 1 < a →
  renyi a p p'' ≤ renyi (2 * a) p p' ^ (1 / 2 : ℝ) * renyi (2 * a - 1) p' p'' ^ (1 / 2 : ℝ)

/-! ## The count -/
/-- The exact count lies above a mixture of discrete Gaussians, whose centres read the second pad value j and the cell k of the dither. -/
def Mixture : Prop := ∀ g ∈ [3, 4], ∃ d : ℕ → ℝ, (∀ k < 2 ^ 64, |d k - 2 ^ (65 - g) * dither g (k / 2 ^ 64)| ≤ 1) ∧ ∀ C w : ℝ, 0 ≤ w → w ≤ 32 →
  RatioLe (.ofReal (1 + 1 / 2 ^ 100))
    (do let k ← unif (Fin (2 ^ 64)); let j ← gauss ς; let n ← gauss ς (C - w * j + d k); pure (n >>> (65 - g)))
    (rounded g (C / 2 ^ (65 - g)) (ς * √(1 + w ^ 2) / 2 ^ (65 - g)))
/-- The count on independent lanes, for a program T that errs by under nine units. -/
def CountNear : Prop := ∀ g ∈ [3, 4], ∀ (C w : ℝ) (T : ℤ → ℕ → ℤ), 0 ≤ w → w ≤ 32 →
  (∀ j k, |j| ≤ padMax → k < 2 ^ 64 → |T j k - (C - w * j + 2 ^ (65 - g) * dither g (k / 2 ^ 64))| < 9) →
  Close (8 * unit + 1 / 2 ^ 92 + 1 / 2 ^ 90) ((fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g)) <$> freeNoise)
    (rounded g (C / 2 ^ (65 - g)) (ς * √(1 + w ^ 2) / 2 ^ (65 - g)))

/-! ## The joins -/
def ToProgram : Prop := PadSize → Program
def ToCount : Prop := Mixture → CountNear
def ToScored : Prop := Program → NonceSize → NoiseLe → CountNear → Excess → Scored
end Ogive.Ints
