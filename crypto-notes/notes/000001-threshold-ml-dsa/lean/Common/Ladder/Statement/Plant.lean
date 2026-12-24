import Common.Ladder.Statement.Forgery
import Common.Ladder.Statement.Convolve
/-! # One SelfTargetMSIS target for many keys on one matrix, by a wide shift

The verifier reads only the high part `t₁`, which has 15,360 bits. The bound of ML-DSA-65's SelfTargetMSIS leaves room on the
side of `z` for a shift `g` with coefficients in `[-4089, 4089]`, which has 16,637 bits: `524091 + 49 · 4089 = 724452` is at most
`724481 = 523777 + 49 · 4096`, and 4,090 is too wide. So the high part of `t + A g` is statistically near to that of a uniform
vector, in the mean over `A` and `t` (at `A = 0` it is far).

`Planted` starts from `N` uniform keys, and there one target serves all keys with no term of MLWE, at `2^-190` per key
for a uniform matrix.
`Shifts` does the same with short shifts, and pays one term of MLWE per key. Real keys reach that game through the `N` terms
of `Samples`, and `PlantedKeys` joins the two steps. All games are key-only forgery. -/
noncomputable section
namespace Common.Ladder
open Classical Finset
open scoped BigOperators
variable {W : World} {N : ℕ}

/-- The shift: coefficients uniform on `[-4089, 4089]`. -/
def wideShift : PMF (Vec 5 ℤ) := boxInt 5 (-4089) 8178
/-- A key with the high part of `t + A g` and a fresh low part. -/
def plantedKey (A : Mat) (t : Vec 6 Fq) (g : Vec 5 ℤ) : PMF (Vec 6 Fq) := refill (high (t + A.app (modq g)))
/-- The distance of a planted key from a uniform one, given the matrix and the target, in the mean over the target. -/
def plantGap (A : Mat) : ℝ := 𝔼 t, statDist (wideShift.bind (plantedKey A t)) (unif (Vec 6 Fq))
/-- The mean of that distance over the world's matrix. -/
def World.plantLoss (W : World) : ℝ := (mean (W.env.law W.matrix) fun a => .ofReal (plantGap a.2)).toReal
/-- Every key is planted from the one target, and the output takes the shift out of `z`. -/
def toStmsisPlant (B : ManyOnly W N) (a : Rho × Mat) (t : Vec 6 Fq) : W.Prog World.Target := do
  let g ← sample (each N fun _ => wideShift)
  let k ← sample (each N fun j => plantedKey a.2 t (g j))
  let (i, m, s) ← B a k
  let (mu, w1, c) ← recompute W.hash (.of a (k i)) m s
  pure (mu, w1, s.z - scale c (modq (g i)))
/-- **Planting in all keys.** A key-only forgery under one of `N` uniform keys on one matrix solves ML-DSA-65's own instance
of SelfTargetMSIS, up to a statistical term for each key. Real keys add `N` terms of MLWE (`PlantedKeys`). -/
def Planted : Prop := ∀ (W : World) (N ω : ℕ) (B : ManyOnly W N), W.Consistent →
  uniformKeys ω B ≤ W.stmsis65 (toStmsisPlant B) + N * World.plantLoss W
/-- The term is under `2^-190` for a uniform matrix. For a fixed ExpandA it is the mean of `plantGap` over a uniform seed.
No claim bounds it for the standard's function, where it is an assumption on SHAKE128. A constant seed needs `plantGap`
at its own matrix, and a seed chosen among `n` needs `n` times the mean. -/
def PlantedSize : Prop := 𝔼 A, plantGap A ≤ 1 / 2 ^ 190 ∧ World.plantLoss .rom ≤ 1 / 2 ^ 190 ∧
  (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), World.plantLoss (.romWith ν) ≤ 1 / 2 ^ 190) ∧
  ∀ H expandA, World.plantLoss (.plain H expandA) = 𝔼 rho, plantGap (expandA rho)
/-- The reduction makes three calls of the hash beyond the forger's calls. -/
def PlantedCount : Prop := ∀ (W : World) (N : ℕ) (B : ManyOnly W N) o n k, (∀ y, (W.hash y).Calls o k) →
  (∀ a t, (B a t).Calls o n) → ∀ a t, (toStmsisPlant B a t).Calls o (n + 3 * k)
/-- The probability of a forgery under one of `N` keys on one matrix, with independent secrets from `χ`. -/
def drawnKeys (χ : PMF Pair) (ω : ℕ) (B : ManyOnly W N) : ℝ := W.Pr do
  let a ← W.matrix; let s ← sample (each N fun _ => χ)
  forgesAny (fun _ => True) ω B a fun i => image a.2 (s i)
/-- The distinguisher for key `τ`: earlier keys are real, later keys uniform, and it accepts if `B` forges. -/
abbrev toMlweAt (χ : PMF Pair) (ω : ℕ) (B : ManyOnly W N) (τ : Fin N) : W.Distinguisher (Vec 6 Fq) :=
  atSample χ (forgesAny (fun _ => True) ω B) τ
/-- **Real keys on one matrix.** `N` keys cost `N` terms of MLWE, one term of SelfTargetMSIS and the statistical term. For
stock keys in the random oracle model all terms are ML-DSA-65's own instances, beside `N / 2^190`. Each distinguisher makes
four calls of the hash beyond the forger's calls. -/
def PlantedKeys : Prop :=
  (∀ (W : World) (N ω : ℕ) (χ : PMF Pair) (B : ManyOnly W N), W.Consistent →
    drawnKeys χ ω B ≤ ∑ τ, W.mlwe χ (toMlweAt χ ω B τ) + W.stmsis65 (toStmsisPlant B) + N * World.plantLoss W) ∧
  (∀ (N ω : ℕ) (B : ManyOnly .rom N), drawnKeys Stock.key ω B ≤
    ∑ τ, World.rom.mlwe65 (toMlweAt Stock.key ω B τ) + World.rom.stmsis65 (toStmsisPlant B) + N / 2 ^ 190) ∧
  ∀ (W : World) (N ω : ℕ) (χ : PMF Pair) (B : ManyOnly W N) τ o n k, (∀ y, (W.hash y).Calls o k) →
    (∀ a t, (B a t).Calls o n) → ∀ a t, (toMlweAt χ ω B τ a t).Calls o (n + 4 * k)
end Common.Ladder
