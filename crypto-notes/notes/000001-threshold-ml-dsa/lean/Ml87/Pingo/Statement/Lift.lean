import Ml87.Pingo.Statement.Ladder
/-! # The lift: a ramp key is a stock key plus noise

A game reads the hidden sum `s*` only through known values `y`, the fraction `φ` of `s* + F` and `t = Ā ⌊s* + F⌋`, for a vector `F` that it fixes
before. It can add a known vector to `t` itself. Values on the grid `2⁻¹⁰ ℤ` are written as integers, in steps of the grid. The claim names both programs of its
right side: the reduction to ML-DSA-87's MLWE, and the solver that runs the game on a given matrix and a given `t`. Each runs the game once and makes no
call of its own. The file is that of the lift modulo 9 (`RoomLocal/Statement/Lift`) with five classes and a width for each part.

**Premise.** `Near` is the closeness that Lemma 2 of `proofs/pingo-keys.md` gives with `λ = 3 n_p ϑ(v₀/2)`, and `Λ_L` stands for `3840 λ`. That a ramp
meets it is no part of this file.

**Deviations and levels.** The factor `K_α` is read at any deviations `ρ` up to those of the hidden sum, where it is no smaller. The levels of the quantiles have 400 bits and
cost `2⁻³⁸⁰` for deviations up to 4, which hold the keys of all rows in `Statement/Ramp`. A cap is needed, since this error grows with the number of values that a quantile
can take.

**Not priced.** Both programs draw the known values and a grid Gaussian exactly, as the model of `proofs/pingo.md` allows, and evaluate the centre `m`. The reduction compares its
levels with exact values of a distribution function. Work is not counted, and the verdict of the game may be any proposition. -/
noncomputable section
namespace Ml87.Pingo.Lift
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
  /-- The distribution of each coefficient of `2¹⁰ s*` given `y`. -/
  hidden : Known → (Fin (7 * 256) → PMF ℤ) × (Fin (8 * 256) → PMF ℤ)
  /-- The game until it fixes `F`. -/
  first : Rho × Mat → Known → W.Prog (State × Pair)
  /-- The rest of the game, on `φ` and `t`, with its verdict on the event. -/
  last : State → Pair → Vec 8 Fq → W.Prog Prop
namespace Game
variable {W : World} (G : Game W) (ϱ : ℝ × ℝ) (m : G.Known → Vec 7 ℝ × Vec 8 ℝ)
/-- The chance of the event in the game. -/
def real : ℝ := W.Pr do
  let a ← W.matrix; let y ← sample G.known; let s ← sample (indep₂ (G.hidden y).1 (G.hidden y).2)
  let (σ, F) ← G.first a y
  G.last σ (fraction (s + F)) (Common.image a.2 (whole (s + F)))
/-- Given `y`, no mass of a coefficient passes `e^λ` times that of the grid Gaussian with the centre `m y` (in steps) and the deviation `ϱ` (in integer units). -/
def Near (lam : ℝ) : Prop := ∀ y, (∀ j, RatioLe (.ofReal (exp lam)) ((G.hidden y).1 j) (gauss (2 ^ 10 * ϱ.1) ((m y).1 j))) ∧
  ∀ j, RatioLe (.ofReal (exp lam)) ((G.hidden y).2 j) (gauss (2 ^ 10 * ϱ.2) ((m y).2 j))
/-- The start of both programs: `y`, the first part of the game, and `φ` from a grid Gaussian. It also gives the centres of the integer part. -/
def start (a : Rho × Mat) : W.Prog (G.State × Pair × (Vec 7 ℝ × Vec 8 ℝ)) := do
  let y ← sample G.known; let (σ, F) ← G.first a y
  let φ := fraction ((← sample (gaussAt (2 ^ 10 * ϱ.1) (2 ^ 10 * ϱ.2) (m y))) + F)
  pure (σ, φ, fun j => ((m y).1 j + F.1 j - φ.1 j) / 2 ^ 10, fun j => ((m y).2 j + F.2 j - φ.2 j) / 2 ^ 10)
/-- The solver of `Pr'`, on a given matrix and a given `t`. -/
def solver : W.Distinguisher (Vec 8 Fq) := fun a t => do let (σ, φ, _) ← G.start ϱ m a; G.last σ φ t
end Game
/-- The value `ν` from a level of 400 bits: the least integer at which the distribution function of `Ladder.rest a c` reaches the middle of the level's interval. -/
def quantile (a c : ℝ) : PMF ℤ :=
  (unif (Fin (2 ^ 400))).map fun u => sInf {x : ℤ | (2 * u.val + 1 : ℝ) / 2 ^ 401 ≤ below 5 (gauss a c) (x - 2)}
/-- The reduction adds the image of `ν` to its sample `b`. -/
def Game.reduction {W : World} (G : Game W) (ϱ : ℝ × ℝ) (m : G.Known → Vec 7 ℝ × Vec 8 ℝ) : W.Distinguisher (Vec 8 Fq) := fun a b => do
  let (σ, φ, c) ← G.start ϱ m a
  let ν ← sample (indep₂ (fun j => quantile ϱ.1 (c.1 j)) fun j => quantile ϱ.2 (c.2 j))
  G.last σ φ (b + Common.image a.2 ν)
/-- The moment of order `α` of five times the masses of the classes modulo 5, for the deviation `a` and the centre `c`. -/
def moment (a c α : ℝ) : ℝ≥0∞ := (∑ r : Fin 5, (5 * classMass 5 (gauss a c) r.val) ^ α) / 5
/-- `K_α` at the deviations `a` of the two parts. -/
def K (a : ℝ × ℝ) (α : ℝ) : ℝ≥0∞ := (⨆ c, moment a.1 c α) ^ 1792 * (⨆ c, moment a.2 c α) ^ 2048

/-- **The lift**, for `0 < ρ ≤ ϱ ≤ 4` in each part and each `α > 1`, in any world. The factor is finite. -/
def Lifts : Prop := ∀ (W : World) (G : Game W) (ϱ ρ : ℝ × ℝ) m (lam α : ℝ), 0 < ρ.1 → 0 < ρ.2 → ρ.1 ≤ ϱ.1 → ρ.2 ≤ ϱ.2 → ϱ.1 ≤ 4 → ϱ.2 ≤ 4 →
  1 < α → G.Near ϱ m lam → K ρ α ≠ ⊤ ∧ G.real ≤ exp (3840 * lam) * (K ρ α).toReal ^ (1 / α) *
    (W.mlwe87 (G.reduction ϱ m) + 1 / 2 ^ 380 + onUniform W (G.solver ϱ m)) ^ (1 - 1 / α)
/-- **Both programs call the oracles as the game does.** -/
def Calls : Prop := ∀ (W : World) (G : Game W) (ϱ : ℝ × ℝ) m (o : W.Q → Bool) (n n' : ℕ), (∀ a y, Law.Calls o (G.first a y) n) →
  (∀ σ φ t, Law.Calls o (G.last σ φ t) n') → ∀ a t, Law.Calls o (G.reduction ϱ m a t) (n + n') ∧ Law.Calls o (G.solver ϱ m a t) (n + n')
end Ml87.Pingo.Lift
