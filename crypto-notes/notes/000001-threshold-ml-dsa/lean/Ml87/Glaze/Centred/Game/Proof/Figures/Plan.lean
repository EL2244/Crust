import Ml87.Glaze.Centred.Game.Statement.Figures
import Ml87.Glaze.Centred.Game.Proof.Premises.Defs
import Glaze.Statement.Attempt
-- A copy of `Glaze.Centred.Game.Proof.Figures.Plan` at the constants of ML-DSA-87.
/-! # The parts of the proof of the four figures -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

/-! ## One uniform direction -/
/-- The half moments `E[u₊^k]` of one coordinate, with the value `1/2` at `k = 0`. -/
def halfMoment : ℕ → ℚ
  | 0 => 1 / 2
  | 1 => Nat.doubleFactorial 255 / (2 ^ 129 * Nat.factorial 128)
  | k + 2 => halfMoment k * (k + 1) / (k + 257)
def HalfMoments : Prop := ∀ k : ℕ, ∫ u in Set.Ioi 0, u ^ k ∂projLaw 256 1 = halfMoment k
def SphereMgf : Prop := ∀ v : Vec 257, ∫ u, exp ⟪v, u⟫ ∂sphereLaw 257 ≤ exp (‖v‖ ^ 2 / 514)
def LongRare : Prop := sphereLaw 257 {u | ∃ t, 3280 < |round (2 ^ 12 * u t)|} ≤ 2 ^ (-185.2 : ℝ)
def NormRare : Prop := sphereLaw 257 {u | 4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2} ≤ 2⁻¹ ^ 180
/-- The errors of the rounding have nearly the moments of independent uniform errors. -/
def RoundingMgf : Prop := ∀ y : Vec 257, y ≠ 0 → ‖y‖ ≤ 160 → let x := ‖y‖ / (2 * √257)
  ∫ u, exp (∑ t, y t * (2 ^ 12 * u t - round (2 ^ 12 * u t))) ∂sphereLaw 257 ≤ 1.05 * (sinh x / x) ^ 257
def Fails : Prop := ∀ R : Rotation, R.NearHaar → ∀ ρ ∈ rows, ∀ κ c, Short κ → Fit c →
  ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2 → failure ρ R κ c True ≤ .ofReal (2⁻¹ ^ 169)

/-! ## The cheaters -/
def lo (s : ℕ) : ℝ := lowTable.getD s 0 / 1024
def hi (s : ℕ) : ℝ := highTable.getD s 0 / 1024
/-- `Y(u)`, for a shell with its due chance. -/
def bare : Measure ℝ := excessLaw 256 1 (ZMod 32 × ZMod 32) (fun j => lo (shell j.1 j.2)) fun j => hi (shell j.1 j.2)
/-- A bound in increasing convex order on what the rounding of the matrix adds, where `b` bounds `β B`. -/
def blur (b : ℝ) : Measure ℝ := (gaussianReal 0 (π / 2 * (b / 2 ^ 14) ^ 2).toNNReal).map (excess 18.25 23.6)
/-- Slack, cut, rounding of `B²/2` and the shift in `NearHaar.tails`. -/
def margin (b : ℝ) : ℝ := 0.0036003 + 23.6 * 2.1 / 10 ^ 5 * b
def worst (b : ℝ) : Measure ℝ := (bare.prod (blur b)).map fun p => margin b + b * p.1 + p.2
def extreme (b : ℝ) : Measure ℝ := (blur b).map fun x => margin b + 23.6 * (1 + 2⁻¹ ^ 16) * b + x
/-- The measure that covers one cheater's extreme score, short of `∓B²/2`. -/
def cover (b : ℝ) : Measure ℝ := (1 + 2 ^ (-21.5 : ℝ) : ℝ≥0∞) • worst b + (2 ^ (-169.9 : ℝ) : ℝ≥0∞) • extreme b
def Tame (F : ℝ → ℝ) : Prop := ConvexOn ℝ Set.univ F ∧ Monotone F ∧ (∀ x, 0 ≤ F x) ∧ ∃ C s, ∀ x, F x ≤ C * exp (s * x)
/-- **Lemma 3**, for a rotation that is near Haar. -/
def Covered : Prop := ∀ R : Rotation, R.NearHaar → ∀ ρ ∈ rows, ∀ b, 4101 / 4096 * ρ.B ≤ b →
  ∀ (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (F : ℝ → ℝ), Tame F →
  let top := ∫⁻ y, .ofReal (F (∑ i, y i)) ∂Measure.pi fun _ : Fin #C => cover b
  mean (tossed ρ R) (fun ω => ind (Provable C e ω c) * .ofReal (F (most C e ω c * unit + #C * (ρ.B ^ 2 / 2)))) ≤ top ∧
  mean (tossed ρ R) (fun ω => ind (Provable C e ω c) * .ofReal (F (-(least C e ω c * unit) - #C * (ρ.B ^ 2 / 2)))) ≤ top

/-! ## The honest scores -/
/-- The variance of `h` uncut scores with their dither. -/
def spread (ρ : Row) (h : ℕ) : ℝ := h * (ρ.B ^ 2 + Prem.s2)
/-- **Lemma 5 (a)**, on the grid. -/
def LackMass : Prop := ∀ ρ ∈ rows, ∀ (h : ℕ) (most least : ℤ) (lam : ℝ), 1 ≤ h → h ≤ 9 → 0 ≤ lam →
  ∑' v, Game.lack ρ h most least v ≤ .ofReal ((1 + 2⁻¹ ^ 150) *
    (lackLow 128 combTable √(spread ρ h) (ρ.level / 1000) (most * unit + 1 / 10 ^ 10) +
      2.03 * 2⁻¹ ^ 78 * h * exp (most * unit - ρ.level / 1000) +
      2⁻¹ ^ ρ.chain * exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10 - least * unit) + spread ρ h * (lam ^ 2 + lam) / 2)))
/-- A pass outside the safe case is a wrap, and Chernoff's bound on the honest scores. -/
def WrapMass : Prop := ∀ (R : Rotation), ∀ ρ ∈ rows, ∀ (C : Finset (Party ρ)) (h : ℕ) e (ω : Party ρ → Twist R) c (s : ℝ),
  1 ≤ h → h ≤ 9 → 0 ≤ s → s ≤ 100 →
  mean (total ρ h) (fun v => ind ((∃ p, Passes C e ω c v.1 p) ∧ ¬ (v.2 ∧ Safe C e ω c v.1))) ≤ ind (Provable C e ω c) * .ofReal (1.001 *
    (exp (s * (most C e ω c * unit - 11.4) + spread ρ h * (s ^ 2 - s) / 2) +
      exp (s * (-(least C e ω c * unit) - 12) + spread ρ h * (s ^ 2 + s) / 2)))

/-! ## The mean of the lack -/
/-- The transform of the terms `K < 0`. -/
def lowTransform (t : ℝ) : ℝ := (∑ J, exp (t * combTable J)) / 128 * (2 ^ (1 - t) / (2 * (1 - 2 ^ (1 - t))))
/-- The mean of `δ` is at most an integral over the size of the transform on a vertical line. -/
def Inversion : Prop := ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (s Λ a t : ℝ), 0 < s → 1 < t →
  (∀ r, Integrable (fun y => exp (r * y)) μ) →
  ∫⁻ y, .ofReal (lackLow 128 combTable s Λ (∑ i, y i + a)) ∂(Measure.pi fun _ : Fin n => μ) ≤
    .ofReal (exp (s ^ 2 * (t ^ 2 - t) / 2 + t * (a - Λ)) * lowTransform t / t / π *
      ∫ w in Set.Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ y, Complex.exp ((t + w * Complex.I) * y) ∂μ‖ ^ n)
/-- The transform of `Y(u)`, and of the covering measure on the real line. -/
def bareTransform (z : ℂ) : ℂ := ∫ y, Complex.exp (z * y) ∂bare
def coverMgf (b t : ℝ) : ℝ := ∫ y, exp (t * y) ∂cover b
/-- The three parts of the mean lack, and the bound on a wrap, for `h` honest signers and `T' - h` cheaters. -/
def lowPart (ρ : Row) (h : ℕ) (b t : ℝ) : ℝ :=
  exp (spread ρ h * (t ^ 2 - t) / 2 + t * (1 / 10 ^ 10 - (ρ.T' - h : ℕ) * (ρ.B ^ 2 / 2) - ρ.level / 1000)) * lowTransform t / t / π *
    ∫ w in Set.Ioi (0 : ℝ), exp (-(√(spread ρ h) * w) ^ 2 / 2) * ‖∫ y, Complex.exp ((t + w * Complex.I) * y) ∂cover b‖ ^ (ρ.T' - h)
def cutPart (ρ : Row) (h : ℕ) (b : ℝ) : ℝ :=
  2.03 * 2⁻¹ ^ 78 * h * exp (-(ρ.level / 1000)) * (exp (-(ρ.B ^ 2 / 2)) * coverMgf b 1) ^ (ρ.T' - h)
def highPart (ρ : Row) (h : ℕ) (b lam : ℝ) : ℝ :=
  2⁻¹ ^ ρ.chain * exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10) + spread ρ h * (lam ^ 2 + lam) / 2) *
    (exp (lam * (ρ.B ^ 2 / 2)) * coverMgf b lam) ^ (ρ.T' - h)
def wrapPart (ρ : Row) (h : ℕ) (b s : ℝ) : ℝ :=
  1.001 * (exp (-(s * 11.4) + spread ρ h * (s ^ 2 - s) / 2) * (exp (-(s * (ρ.B ^ 2 / 2))) * coverMgf b s) ^ (ρ.T' - h) +
    exp (-(s * 12) + spread ρ h * (s ^ 2 + s) / 2) * (exp (s * (ρ.B ^ 2 / 2)) * coverMgf b s) ^ (ρ.T' - h))
/-- The computation on one row, with the figure `W` for the lack. -/
def Computed (ρ : Row) (W : ℝ) : Prop := ∃ b t lam s : ℝ, 4101 / 4096 * ρ.B ≤ b ∧ 1 < t ∧ 0 ≤ lam ∧ 0 ≤ s ∧ s ≤ 100 ∧ ∀ h, ρ.fewest ≤ h → h ≤ ρ.m →
  (1 + 2⁻¹ ^ 150) * (lowPart ρ h b t + cutPart ρ h b + highPart ρ h b lam) ≤ W / 2 ^ 72 ∧ wrapPart ρ h b s ≤ 2⁻¹ ^ 212

end Glaze.Game.Qty
