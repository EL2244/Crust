import Ml87.Glaze.Centred.Game.Proof.Premises.Release
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Groups.Statement.Ripple
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Defs` for keys on small groups.
/-! # The widened score: shared definitions -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix


abbrev Signs := Glaze.Party (15 * 256) 256
/-- The signer for the rest `x/D` at the challenge `c`. -/
abbrev partyAt (L : Line) (x : Pair) (κ : Fin 128 → ℤ) (c : Chal) : Signs := (L.checked x κ).party fun k => c k
/-- The widened score at the latent `g`. -/
def wscore (t : ℝ) (P : Signs) (g : Vec 257) : ℝ := P.padded (√(1 + t) • g) - t * ‖g‖ ^ 2 / 2 + 257 / 2 * log (1 + t)
/-- The mass of a nonce, and of nonce and score, for a latent with the measure `μ`. -/
def nonceMass (t : ℝ) (A : Mat) (P : Signs) (μ : Measure (Vec 257)) (y : Coef) : ℝ≥0∞ := ∫⁻ g, nonceLaw (images A) P (√(1 + t) • g) y ∂μ
def massOf (t : ℝ) (A : Mat) (P : Signs) (μ : Measure (Vec 257)) (y : Coef) (n : ℤ) : ℝ≥0∞ :=
  ∫⁻ g, nonceLaw (images A) P (√(1 + t) • g) y * dithered (wscore t P g) n ∂μ
/-- The mass of a score that reads no key, for a radius with the measure `ν`. -/
def freeMass (L : Line) (ν : Measure ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ p, dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2) n ∂ν.prod (sphereLaw 257)
/-- `ω²`. -/
def omega (L : Line) : ℝ := (L.checked 0 0).reserve
/-- What the proofs read of a line. -/
structure LineFacts (L : Line) : Prop where
  size : 1 ≤ L.T' ∧ L.T' ≤ L.N ∧ 1 ≤ L.fewest ∧ L.m ≤ 9
  t : 0.00015 ≤ L.t ∧ L.t ≤ 0.0012
  B : 0.025 ≤ L.B ∧ L.B ≤ 0.15
  omega : 0.015 ≤ omega L ∧ omega L ≤ 0.08
  dev : 20000 ≤ L.dev.1 ∧ 3800 ≤ L.dev.2
  scale : 0 < L.scale
  zero : L.dev.2 ≤ L.devZero ∧ L.devZero ≤ L.dev.1
  comb : L.comb ≠ 64
/-- What the proofs read of an honest signer at an admissible challenge. -/
structure Signer (L : Line) (A : Mat) (P : Signs) : Prop where
  honest : Honest (images A) (2⁻¹ ^ 110) P
  len : P.len = L.B / √(1 + L.t)
  gap : (L.reserve / 10 ^ 4 : ℝ) ^ 2 / (1 + L.t) ≤ P.gap
  room : ((1 - omega L) • P.cov - P.lift * P.liftᵀ).PosSemidef
  smooth : ∀ S, (S - omega L • P.cov).PosSemidef → (images A).Smooth S (2⁻¹ ^ 110)

/-! ## The comb of a line -/
/-- The size of a coefficient, and the level. -/
def coef (L : Line) (k : ℕ) : ℝ := if L.comb = 64 then ‖coeff shortTable k‖ else ‖coeff combTable k‖
def lev (L : Line) : ℝ := if L.comb = 64 then level shortTable else level combTable
/-- A score with the distribution `ν` under the weight `e^θ`, with its dither. -/
def untilted (ν : Measure ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ θ, .ofReal (exp (-θ)) * dithered θ n ∂ν

/-! ## The bounds of lemma W2 -/
/-- A score that is quadratic in the normal vector `x`. -/
def quad {n : ℕ} (a τ : ℝ) (k x : Fin n → ℝ) : ℝ := a - ∑ j, k j * x j - τ / 2 * ∑ j, x j ^ 2
/-- The two factors of one coordinate in `M_φ`, for the variance `v` and the slope `z`. -/
def pre (b v : ℝ) : ℝ := (√√(1 + b * v ^ 2))⁻¹
def fall (φ b v z : ℝ) : ℝ := exp (-(φ ^ 2 * v * z ^ 2) / (2 * (1 + b * v ^ 2)))
/-- `b = φ² t'²`, the exponent of the bound on a moment at the order `s'`, and the gain in front of a second moment. -/
def bee (L : Line) (φ : ℝ) : ℝ := (φ * (L.t / (1 + L.t))) ^ 2
def expo (L : Line) (s φ : ℝ) : ℝ := let b := bee L φ; let w := omega L; let D := 1 + b * w ^ 2 + s * b * w * (1 - w)
  φ ^ 2 / (2 * (1 + L.t) ^ 3) * (L.B ^ 2 * w / D + max ((L.reserve / 10 ^ 4 : ℝ) ^ 2 - w * L.B ^ 2) 0 / ((1 + b * s ^ 2 / (4 * (s - 1))) * D))
def front (L : Line) (φ : ℝ) : ℝ := (√√(1 + bee L φ * (2 * omega L - omega L ^ 2)))⁻¹ ^ 257
/-- What the proof reads of the hidden part of a score, given the nonce: its distribution `ν` under the weight `e^θ`, and two bounds `F ≤ E` on its characteristic function with their moments. -/
structure Wave (L : Line) (A : Mat) (P : Signs) (ν : Coef → Measure ℝ) (F E : ℝ → Coef → ℝ) : Prop where
  prob : ∀ y, IsProbabilityMeasure (ν y)
  mass : ∀ y n, Inside (image A (parts y)) → Within (.ofReal (1 + 2⁻¹ ^ 108)) (massOf L.t A P (spherical (chiLaw 257)) y n)
    (.ofReal (JointTest.normal P.cov (fun i => y i + P.shift i) / ((images A).share * kept A)) * untilted (ν y) n)
  char : ∀ φ y, ‖charFun (ν y) φ‖ ≤ F φ y
  le : ∀ φ φ' y, 0 ≤ φ' → φ' ≤ φ → 0 ≤ F φ y ∧ F φ y ≤ E φ' y
  two : ∀ φ w, 0 ≤ φ → φ ≤ freq 128 → mean (onCoset (images A) P w) (fun y => .ofReal (F φ y ^ 2)) ≤ .ofReal (es * (front L φ * exp (-expo L 2 φ)) ^ 2) ∧
    mean (onCoset (images A) P w) (fun y => .ofReal (E φ y ^ 2)) ≤ .ofReal (es * exp (-expo L 2 φ) ^ 2)
  high : ∀ φ w, 0 ≤ φ → φ ≤ freq 128 → mean (onCoset (images A) P w) (fun y => .ofReal (E φ y ^ 16)) ≤ .ofReal (es * exp (-expo L (16 * (1 + L.t)) φ) ^ 16) ∧
    (∑' y, if image A (parts y) = w then nonceMass L.t A P (spherical (chiLaw 257)) y * .ofReal (E φ y ^ 16) else 0) ≤
      inside w * .ofReal (es * exp (-expo L (16 * (1 + L.t)) φ) ^ 16)

end Glaze.Game.Joined.Rip
