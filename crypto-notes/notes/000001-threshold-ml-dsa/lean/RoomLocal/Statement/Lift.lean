import Common.Ladder.Statement.Convolve
import Rime.Model.Functions
/-! # The lift modulo 9

A game reads the hidden sum `s*` only through known values `y`, the fraction `φ` of `s* + K` and `t = Ā ⌊s* + K⌋`. Values on the grid `2⁻¹⁰ ℤ` are
written as integers, in steps of the grid. The claim names both programs of its right side: the reduction to ML-DSA-65's MLWE, and the solver that
runs the game on a given matrix and a given `t`. Each runs the game once and makes no call of its own.

Both draw the known values and a grid Gaussian exactly, as the model of `proofs/rime.md` allows, and the reduction compares a level of 400 bits with exact
values of a distribution function. Both evaluate the centre `m`, and the verdict of the game may be any proposition. Work is not counted. A cap, here `ϱ ≤ 100`, is needed since the error of a level of 400 bits grows with the
number of values that a quantile can take. That a design meets `Near` is left out here. `CorrelatedParts.lifts` shows it for correlated parts under a premise on the variances, and Lemma 5 of
`proofs/rime-wider.md` treats the hidden sum of the ramp. A step to MLWE with continuous errors is left out too. -/
noncomputable section
namespace RoomLocal
open Classical Common Common.Ladder Finset Real
open scoped ENNReal

/-- `2¹⁰ φ` and `⌊·⌋` of a grid vector. -/
def fraction (S : Pair) : Pair := (fun j => S.1 j % 2 ^ 10, fun j => S.2 j % 2 ^ 10)
def whole (S : Pair) : Pair := (fun j => S.1 j / 2 ^ 10, fun j => S.2 j / 2 ^ 10)
/-- A game in two parts. The coefficients of the hidden sum are independent given the known values. -/
structure Game (W : World) where
  (Known State : Type)
  /-- The known values `y`. -/
  known : PMF Known
  /-- The distribution of each coefficient of `s*` given `y`. -/
  hidden : Known → (Fin (5 * 256) → PMF ℤ) × (Fin (6 * 256) → PMF ℤ)
  /-- The game until it fixes `K`. -/
  first : Rho × Mat → Known → W.Prog (State × Pair)
  /-- The rest of the game, on `φ` and `t`, with its verdict on the event. -/
  last : State → Pair → Vec 6 Fq → W.Prog Prop
namespace Game
variable {W : World} (G : Game W) (ϱ : ℝ × ℝ) (m : G.Known → Vec 5 ℝ × Vec 6 ℝ)
/-- The chance of the event in the game. -/
def real : ℝ := W.Pr do
  let a ← W.matrix; let y ← sample G.known; let s ← sample (indep₂ (G.hidden y).1 (G.hidden y).2)
  let (σ, K) ← G.first a y
  G.last σ (fraction (s + K)) (Common.image a.2 (whole (s + K)))
/-- Given `y`, no mass of a coefficient passes `e^λ` times that of the grid Gaussian with the centre `m y` (in steps) and the deviation `ϱ` (in integer units). -/
def Near (lam : ℝ) : Prop := ∀ y, (∀ j, RatioLe (.ofReal (exp lam)) ((G.hidden y).1 j) (gauss (2 ^ 10 * ϱ.1) ((m y).1 j))) ∧
  ∀ j, RatioLe (.ofReal (exp lam)) ((G.hidden y).2 j) (gauss (2 ^ 10 * ϱ.2) ((m y).2 j))
/-- The start of both programs: `y`, the first part of the game, and `φ` from a grid Gaussian. It also gives the centres of the integer part. -/
def start (a : Rho × Mat) : W.Prog (G.State × Pair × (Vec 5 ℝ × Vec 6 ℝ)) := do
  let y ← sample G.known; let (σ, K) ← G.first a y
  let φ := fraction ((← sample (gaussAt (2 ^ 10 * ϱ.1) (2 ^ 10 * ϱ.2) (m y))) + K)
  pure (σ, φ, fun j => ((m y).1 j + K.1 j - φ.1 j) / 2 ^ 10, fun j => ((m y).2 j + K.2 j - φ.2 j) / 2 ^ 10)
/-- The solver, which runs the game on a given matrix and a given `t`. -/
def solver : W.Distinguisher (Vec 6 Fq) := fun a t => do let (σ, φ, _) ← G.start ϱ m a; G.last σ φ t
end Game
/-- The value `ν` from a level of 400 bits: the least integer at which the distribution function of `Ladder.rest a c` reaches the middle of the level's interval. -/
def quantile (a c : ℝ) : PMF ℤ :=
  (unif (Rime.B 50)).map fun u => sInf {x : ℤ | (2 * Rime.le u + 1 : ℝ) / 2 ^ 401 ≤ below 9 (gauss a c) (x - 4)}
/-- The reduction adds the image of `ν` to its sample `b`. -/
def Game.reduction {W : World} (G : Game W) (ϱ : ℝ × ℝ) (m : G.Known → Vec 5 ℝ × Vec 6 ℝ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let (σ, φ, c) ← G.start ϱ m a
  let ν ← sample (indep₂ (fun j => quantile ϱ.1 (c.1 j)) fun j => quantile ϱ.2 (c.2 j))
  G.last σ φ (b + Common.image a.2 ν)
/-- `K_β` at the deviation `ρ`. -/
def K (ρ β : ℝ) : ℝ≥0∞ := (⨆ c : ℝ, (∑ r : Fin 9, (9 * classMass 9 (gauss ρ c) r.val) ^ β) / 9) ^ 2816

/-- **The lift**, for `0 < ρ ≤ ϱ ≤ 100` in both parts and each `β > 1`, in any world. -/
def Lift : Prop := ∀ (W : World) (G : Game W) (ϱ : ℝ × ℝ) m (lam ρ β : ℝ), 0 < ρ → ρ ≤ ϱ.1 → ρ ≤ ϱ.2 → ϱ.1 ≤ 100 → ϱ.2 ≤ 100 → 1 < β →
  G.Near ϱ m lam → .ofReal G.real ≤ .ofReal (exp (2816 * lam)) * K ρ β ^ (1 / β) *
    .ofReal (W.mlwe65 (G.reduction ϱ m) + 1 / 2 ^ 376 + onUniform W (G.solver ϱ m)) ^ (1 - 1 / β)
/-- **The lift at the width 6** loses at most 0.225 bit at an advantage of `2⁻¹²⁸`, at the order 1,116. Here `2⁻¹²⁸` stands for the sum of the three
terms, and `e^(2816 λ)` is left aside. The loss grows at smaller advantages and at smaller widths. -/
def LiftSize : Prop := K 6 1116 ^ (1 / 1116 : ℝ) * (1 / 2 ^ 128) ^ (1 - 1 / 1116 : ℝ) ≤ 2 ^ (0.225 : ℝ) / 2 ^ 128
end RoomLocal
