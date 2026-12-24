import Pingo.Scores.Statement.Fixed

/-! # Lemma F: the parts of the proof that the printed programs meet the table -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Finset Classical Real JointTest Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal Matrix

/-- A vector at 80 bits, on the real scale. -/
def at80 (g : Fin 257 → ℤ) : Glaze.Vec 257 := (2 ^ 80 : ℝ)⁻¹ • real g
/-- The deviations of `Σ₀`. -/
def devs (r : Row) (i : Fin (11 * 256)) : ℝ := √(if i.divNat.val < 5 then (variances r).1 else (variances r).2)

/-- The direction, and the unit vector behind it. -/
def DirectionPart : Prop := ∃ behind : (Fin 257 → ℤ) → Measure (Glaze.Vec 257), (∀ h, IsProbabilityMeasure (behind h)) ∧
  (∀ t, MeasurableSet t → mean hatLaw (fun h => behind h t) ≤ .ofReal (1 + 2 ^ (-86.8 : ℝ)) * Glaze.sphereLaw 257 t) ∧
  ∀ h ∈ hatLaw.support, ∀ᵐ a ∂(behind h), ‖a‖ = 1 ∧ ‖at80 h - a‖ ≤ 2⁻¹ ^ 72
/-- The radius, and the real behind it. -/
def RadiusPart : Prop := ∀ l < 16, ∃ behind : ℤ → Measure ℝ, (∀ x, IsProbabilityMeasure (behind x)) ∧
  (∀ t, MeasurableSet t → mean (radiusProgram l) (fun x => behind x t) ≤ .ofReal (1 + 2⁻¹ ^ 93) * within' 257 l t) ∧
  ∀ x ∈ (radiusProgram l).support, ∀ᵐ ϱ : ℝ ∂(behind x), 0 ≤ ϱ ∧ ϱ ≤ 24.02 ∧ |(x : ℝ) / 2 ^ 112 - ϱ| ≤ 2⁻¹ ^ 111
/-- The rotation in integers. -/
def TurnPart : Prop := ∀ (T : Squares.Vectors) (h : Fin 257 → ℤ), ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56 →
  ‖real (T.turned h) - T.turn (real h)‖ ≤ 3100
/-- The coin of the rounding. -/
def KeepPart : Prop := ∀ c : ℤ, JointTest.Keeps (c / 2 ^ 64) (keepOf c)
/-- The draw of `n₀`. -/
def BasePart : Prop := ∀ r ∈ rows, renyi 16384 (sampled r) (gaussVec (devs r)) ≤ .ofReal (exp (16383 * 2 ^ (-80.96 : ℝ))) ∧
  ∀ n ∈ (sampled r).support, ∀ i, |(n i : ℝ)| ≤ 27 * devs r i
/-- The map `M` and the centre. -/
def CentrePart : Prop := ∀ r ∈ rows, ∀ (D : ℤ) (x : Part), 0 < D → OnScale r D x → ∃ M : Matrix (Fin (11 * 256)) (Fin (11 * 256)) ℝ,
  M * Matrix.diagonal (fun i => devs r i ^ 2) * Mᵀ =
    Matrix.diagonal (fun i => devs r i ^ 2) - (x.party r 0).lift * (x.party r 0).liftᵀ ∧
  (∀ v : Fin (11 * 256) → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2) ∧
  ∀ (g : Fin 257 → ℤ) (g' : Glaze.Vec 257) (n : Nonce), ‖at80 g - g'‖ ≤ 2⁻¹ ^ 63 → ‖g'‖ ≤ 24.02 → (∀ i, |(n i : ℝ)| ≤ 27 * devs r i) →
    ∑ i, ((centreOf r D (scaledRest D x) x.kappa g n i : ℝ) / 2 ^ 64 -
      ((x.party r 0).lift *ᵥ (Glaze.Party.head (m := 256) g').ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ (2 ^ (-46.9 : ℝ)) ^ 2
/-- Line 1 of Score. -/
def UnitsPart : Prop := ∀ r ∈ rows, ∀ (x : Part) (c : Challenge) (g : Fin 257 → ℤ) (g' : Glaze.Vec 257), x.Passes r → Fit c →
  ‖at80 g - g'‖ ≤ 2⁻¹ ^ 63 → ‖g'‖ ≤ 24.02 → |unitsOf r x.kappa c g / 2 ^ 80 - (x.party r c).padded g' / delta| ≤ 2⁻¹ ^ 57

end Pingo.Scores.Fixed
