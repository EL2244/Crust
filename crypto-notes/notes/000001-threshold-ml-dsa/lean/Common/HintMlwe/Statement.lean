import Common.Hardness
import Common.Tools.Mean
/-! # The map from MLWE with a rounded continuous secret to Hint-MLWE

Given the fraction `f` of a continuous secret, the map draws the rest of a discrete Gaussian secret and `N` hints on it.
It works in exact real arithmetic, and needs a bound `B` on the sum of `|c_i|²` at each complex root of `X^256 + 1`.

This is an intermediate step, which ends at MLWE with a rounded Gaussian secret. `Ladder.HintDirect` bounds Hint-MLWE by
ML-DSA-65's own MLWE instance, through a program with counted calls. The secret here is a discrete Gaussian and no stock
key. The number of hints is fixed, and the challenges are uniform and independent of the distinguisher and the hash.
The factor `chi ^ 2` costs nothing in a search game. As a distance it adds `chi ^ 2 - 1`, about `N · 2^-99`. -/
noncomputable section
namespace Common
open Classical Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
variable {β : Type} {n N : ℕ}

/-- The matrix of `s ↦ (c_1 s, .., c_N s)` on `n` ring elements, for `c_i = SampleInBall(o_i)`. -/
def stack (n : ℕ) (o : Fin N → Out) : Matrix (Fin N × Fin (n * 256)) (Fin (n * 256)) ℝ :=
  .of fun i k => scale (sampleInBall (o i.1)) (Pi.single k 1) i.2
/-- The map on one part of the secret, for a secret of width `π`, noise of width `σ` and the bound `B`. With
`s0² = σ² - 4`, `sg² = s0²/B` and `sm² = π² - a²`, it draws `j` around `f` at width `sm` and sets `h = (j - f) sg²/a²`, which
is distributed as the secret plus Gaussian noise of width `sg`. It draws `u` around `C h` with covariance
`s0² (I - C Cᵀ/B)`, and then the hints around `u` at width 2. The result is the mean of `g` over `j` and the hints. -/
def block (π σ a B : ℝ) (o : Fin N → Out) (f : Vec n ℝ) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (each _ fun i => gauss √(π ^ 2 - a ^ 2) (f i)) fun j =>
    ∫⁻ u, mean (each N fun i => each _ fun k => gauss 2 (u (i, k))) (g j) ∂multivariateGaussian
      (WithLp.toLp 2 (stack n o *ᵥ fun k => (j k - f k) * ((σ ^ 2 - 4) / B) / a ^ 2))
      ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ)))
/-- The width `a` with `1/a² = 1/π² + B/(σ² - 4)`: what is left of the secret's width after the hints. -/
def width (π σ B : ℝ) : ℝ := √(1 / π ^ 2 + B / (σ ^ 2 - 4))⁻¹
/-- The distinguisher for `mlweR` that runs `D` on a sample of Hint-MLWE. It rejects if the challenges pass the bound `B`
at some root. It is given as an acceptance probability and not as a program: it runs `D` once, calls no oracle itself, and
draws one real Gaussian vector with a coordinate for each coefficient of each hint. -/
def hintLift (N : ℕ) (π1 π2 σ1 σ2 B : ℝ) (D : Mat → Vec 6 Fq × (Fin N → Hint) → P Prop)
    (A : Mat) (f : Vec 5 ℝ × Vec 6 ℝ) (b : Vec 6 Fq) : ℝ≥0∞ := mean (unif (Fin N → Out)) fun o =>
  if (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef then
    block π1 σ1 (width π1 σ1 B) B o f.1 fun j1 z1 => block π2 σ2 (width π2 σ2 B) B o f.2 fun j2 z2 =>
      .ofReal (Pr (D A (b + image A (j1, j2), fun i => (o i, z1 i, z2 i))))
  else 0
/-- The probability that `N` challenges pass `B` at some root. -/
def Spectrum : Prop := ∀ (N : ℕ) (B x : ℝ), 0 < B → 0 ≤ x → 49 * x < 1 →
  mean (unif (Fin N → Out)) (fun o => ind ¬ (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef) ≤
    .ofReal (128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256)
/-- One part of a real sample: the secret and its hints for the challenges `o`. -/
def realBlock (n N : ℕ) (π σ : ℝ) (o : Fin N → Out) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (each _ fun _ => gauss π) fun s => mean (each N fun _ => each _ fun _ => gauss σ) fun r =>
    g s fun i => scale (sampleInBall (o i)) s + r i
/-- On one part, the map and the real distribution are within a factor of each other, both ways. -/
def Block : Prop := ∀ (n N : ℕ) (π σ B : ℝ) (o : Fin N → Out) (g : Vec n ℤ → (Fin N → Vec n ℤ) → ℝ≥0∞),
  0 < B → 2 < σ → 0 < π → 4 ≤ π ^ 2 - width π σ B ^ 2 → (B • 1 - (stack 1 o).transpose * stack 1 o).PosSemidef →
  let mapped := ∫⁻ e, block π σ (width π σ B) B o (fun i => e i - round (e i))
    (fun j z => g (fun i => round (e i) + j i) z) ∂normal n (width π σ B)
  let chi := ENNReal.ofReal (Real.exp ((N + 1) * n / (11 * 2 ^ 100)))
  realBlock n N π σ o g ≤ chi * mapped ∧ mapped ≤ chi * realBlock n N π σ o g
/-- From the real to the ideal distribution of Hint-MLWE through `mlweR`. The term with `x` bounds the probability that
the challenges pass `B`, and `chi` is the cost of rounding. -/
def HintToRounded : Prop := ∀ (N : ℕ) (π1 π2 σ1 σ2 B x : ℝ) (D : Mat → Vec 6 Fq × (Fin N → Hint) → P Prop),
  0 < B → 0 ≤ x → 49 * x < 1 → 2 < σ1 → 2 < σ2 → 0 < π1 → 0 < π2 →
  4 ≤ π1 ^ 2 - width π1 σ1 B ^ 2 → 4 ≤ π2 ^ 2 - width π2 σ2 B ^ 2 →
  let chi := Real.exp ((N + 1) / 2 ^ 100)
  Pr (do let A ← sample (unif Mat); D A (← sample (hinted N π1 π2 σ1 σ2 True A))) ≤
    128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256
    + chi * mlweR (width π1 σ1 B) (width π2 σ2 B) (hintLift N π1 π2 σ1 σ2 B D)
    + chi ^ 2 * Pr (do let A ← sample (unif Mat); D A (← sample (hinted N π1 π2 σ1 σ2 False A)))
/-- A distinguisher that draws the seed `ρ` itself, which the random oracle model keeps apart from the matrix. -/
def withSeed {T : Type} (D : World.rom.Distinguisher T) (A : Mat) (y : T) : P Prop := do D (← sample (unif Rho), A) y
/-- **Hint-MLWE with Gaussian secret and noise is no easier than MLWE with a rounded secret of the width that is left.** -/
def HintMlweToRounded : Prop := ∀ (N : ℕ) (π1 π2 σ1 σ2 B x : ℝ)
  (D : World.rom.Distinguisher (Vec 6 Fq × (Fin N → Hint))),
  0 < B → 0 ≤ x → 49 * x < 1 → 2 < σ1 → 2 < σ2 → 0 < π1 → 0 < π2 →
  4 ≤ π1 ^ 2 - width π1 σ1 B ^ 2 → 4 ≤ π2 ^ 2 - width π2 σ2 B ^ 2 →
  let chi := Real.exp ((N + 1) / 2 ^ 100)
  World.rom.hintMlwe N (gauss₂ π1 π2) (gauss₂ σ1 σ2) D ≤
    128 * Real.exp (-x * B) / (1 - 49 * x) ^ N + N / 2 ^ 256 + (chi ^ 2 - 1)
    + chi * mlweR (width π1 σ1 B) (width π2 σ2 B) (hintLift N π1 π2 σ1 σ2 B (withSeed D))
/-- The premises can be met at a realistic size: 1,024 hints, a secret of width 20, noise of width 2,048 and the bound
`B = 80,000` leave a width of at least 6, and the challenges pass `B` with probability under `2^-170`. The term
`chi ^ 2 - 1` of the additive form is then about `2^-89`, and leads it. -/
def HintFigures : Prop := 4 ≤ 20 ^ 2 - width 20 2048 80000 ^ 2 ∧ 6 ≤ width 20 2048 80000 ∧
  128 * Real.exp (-(1 / 128) * 80000) / (1 - 49 * (1 / 128)) ^ 1024 + (1024 : ℕ) / 2 ^ 256 ≤ (1 / 2 ^ 170 : ℝ)
end Common
