import Common.Ladder.Statement.Convolve
import Common.HintMlwe.Statement
import Common.Lattice
/-! # Hint-MLWE from ML-DSA-65's own MLWE, by a program

Given Gaussian hints, a Gaussian secret follows its posterior: a discrete Gaussian whose covariance the challenges fix and
whose centre the hints fix (Kim, Lee, Seo and Song, ePrint 2023/623). If that covariance is at least `a²` in every
direction, the secret is a Gaussian of width `a` around a centre that can be drawn apart from it, and such a Gaussian is a
stock key plus an independent value. So a reduction makes hints on a secret of its own, forgets that secret, and turns
its MLWE challenge into the image of a fresh draw from the posterior. Each of its draws is a one-dimensional discrete
Gaussian, a value of `rest` or a uniform value. It computes on real numbers, and the cost of finite precision is not counted. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Matrix

section Part
variable {N : ℕ} (n : ℕ) (π σ : ℝ) (o : Fin N → Out)
/-- The precision (inverse covariance) of one part of the secret, of width `π`, given hints with noise of width `σ`. -/
def precision : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ := (1 / π ^ 2) • 1 + (1 / σ ^ 2) • ((stack n o)ᵀ * stack n o)
/-- Its centre, for the hints `z`. -/
def centre (z : Fin N → Vec n ℤ) : Vec n ℝ :=
  (precision n π σ o)⁻¹ *ᵥ ((1 / σ ^ 2) • ((stack n o)ᵀ *ᵥ fun p => (z p.1 p.2 : ℝ)))
/-- The precision whose covariance is that of `P` less `a²` in every direction. -/
def soft {m : ℕ} (a : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / a ^ 4) • ((1 / a ^ 2) • 1 - P)⁻¹ - (1 / a ^ 2) • 1
/-- A point of the grid `(1/M) ℤ` around the centre, with that covariance, by Klein's sampler. -/
def softCentre (a : ℝ) (M : ℕ) (z : Fin N → Vec n ℤ) : PMF (Vec n ℝ) :=
  (fun x i => (x i : ℝ) / M) <$>
    Lattice.kleinFin _ ((1 / (M : ℝ) ^ 2) • soft a (precision n π σ o)) ((M : ℝ) • centre n π σ o z)
end Part

/-- The sizes: `N` hints, the widths of the secret and of the noise in both parts, the bound `B` on `∑ |c_i|²` at the roots
of `X^256 + 1`, the widths `a₁`, `a₂` at which the stock key is taken out, and the grid `1/M`. -/
structure Hinting where (N M : ℕ) (π₁ π₂ σ₁ σ₂ B a₁ a₂ : ℝ)
/-- The width `b` that hints leave to a secret in the worst direction: `1/b² = 1/π² + B/σ²`. -/
def leftWidth (π σ B : ℝ) : ℝ := √(1 / π ^ 2 + B / σ ^ 2)⁻¹
/-- `a` lies below `b`, and the grid is fine enough for the gap. A large `M` lets `a` come as near to `b` as one likes. -/
def Spare (π σ B a : ℝ) (M : ℕ) : Prop :=
  0 < π ∧ 0 < σ ∧ 3 ≤ a ∧ a < leftWidth π σ B ∧ 1 / a ^ 2 + 1 / (leftWidth π σ B ^ 2 - a ^ 2) ≤ M ^ 2 / 9
namespace Hinting
variable (H : Hinting) {W : World}
def Fit : Prop := 0 < H.B ∧ Spare H.π₁ H.σ₁ H.B H.a₁ H.M ∧ Spare H.π₂ H.σ₂ H.B H.a₂ H.M
abbrev secret : PMF Pair := gauss₂ H.π₁ H.π₂
abbrev noise : PMF Pair := gauss₂ H.σ₁ H.σ₂
/-- The challenges stay within `B` at each root. -/
def Narrow (h : Fin H.N → Hint) : Prop :=
  (H.B • 1 - (stack 1 fun i => (h i).1)ᵀ * stack 1 fun i => (h i).1).PosSemidef
/-- The centres for both parts. -/
def centres (h : Fin H.N → Hint) : PMF (Vec 5 ℝ × Vec 6 ℝ) := do
  pure (← softCentre 5 H.π₁ H.σ₁ (fun i => (h i).1) H.a₁ H.M fun i => (h i).2.1,
    ← softCentre 6 H.π₂ H.σ₂ (fun i => (h i).1) H.a₂ H.M fun i => (h i).2.2)
/-- The reduction. It makes hints on a secret of its own, adds to its challenge the image of what a draw from the posterior
has beyond a stock key, and runs `D` once. -/
def toStock (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))) : W.Distinguisher (Vec 6 Fq) := fun a t => do
  let h ← sample (hintsOf H.N H.noise (← sample H.secret))
  if H.Narrow h then do
    let v ← sample (restAt H.a₁ H.a₂ (← sample (H.centres h)))
    D a (t + image a.2 v, h)
  else pure False
/-- The probabilities that `D` accepts a real and an ideal sample, whose difference is `W.hintMlwe`. -/
def real (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))) : ℝ := W.Pr do
  let a ← W.matrix; let s ← sample H.secret; D a (image a.2 s, ← sample (hintsOf H.N H.noise s))
def ideal (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))) : ℝ := W.Pr do
  let a ← W.matrix; let s ← sample H.secret; D a (← sample (unif _), ← sample (hintsOf H.N H.noise s))
end Hinting
/-- **Hint-MLWE from ML-DSA-65's MLWE,** in every world, as a distance, a factor or a Rényi factor. The term `wide` bounds the
probability that the challenges pass `B`, for any `x`. The slack does not grow with the number of hints, and the reduction
makes no call of its own. The distance is under `2^-128` only from widths near 20 on, while the factor is under 2 from
width 6.2 on and serves proofs against forgery (`KeySizes`). At an advantage of `2^-192` all three are void up to width 3.24 (`LowWidths`). -/
def HintDirect : Prop := ∀ (W : World) (H : Hinting) (x : ℝ) (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))),
  H.Fit → 0 ≤ x → 49 * x < 1 →
  let wide := 128 * Real.exp (-x * H.B) / (1 - 49 * x) ^ H.N + H.N / 2 ^ 256
  let e := W.mlwe65 (H.toStock D)
  |W.hintMlwe H.N H.secret H.noise D - e| ≤ wide + 1 / 2 ^ 239 + 640 * slack H.a₁ + 768 * slack H.a₂ ∧
  H.real D ≤ wide + Real.exp (1 / 2 ^ 240 + 1280 * slack H.a₁ + 1536 * slack H.a₂) * (e + H.ideal D) ∧
  (∀ α : ℝ, 1 < α → H.real D ≤ wide +
    Real.exp (1 / 2 ^ 240 + α * (640 * slack H.a₁ ^ 2 + 768 * slack H.a₂ ^ 2)) * (e + H.ideal D) ^ (1 - 1 / α)) ∧
  ∀ o n, (∀ a y, (D a y).Calls o n) → ∀ a t, (H.toStock D a t).Calls o n
end Common.Ladder
