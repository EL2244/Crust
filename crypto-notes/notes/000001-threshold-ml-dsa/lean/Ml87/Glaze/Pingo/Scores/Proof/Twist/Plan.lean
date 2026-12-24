import Ml87.Glaze.Pingo.Scores.Proof.TwistSpec
-- A copy of `Pingo.Scores.Proof.Twist.Plan`, cut to what is used here, with no constant changed.
/-! # Lemma R: the reals behind the words, and the parts of the proof -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Glaze.Game.Spec
open Common hiding Vec
open scoped ENNReal

/-- Two uniform reals. -/
def unit : Measure (ℝ × ℝ) := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
/-- Their first 64 bits. -/
def word (u : ℝ × ℝ) : Words := (Fin.ofNat _ ⌊2 ^ 64 * u.1⌋₊, Fin.ofNat _ ⌊2 ^ 64 * u.2⌋₊)
/-- The exact radius of a pair. -/
def ray (u : ℝ × ℝ) : ℝ := √(-2 * log u.1)
/-- The exact normal values of a pair. -/
def normals (u : ℝ × ℝ) : ℝ × ℝ := (ray u * cos (2 * π * u.2), ray u * sin (2 * π * u.2))
/-- The first word is not small. -/
def big : Set (ℝ × ℝ) := {u | 2 ^ 28 ≤ (word u).1.val}
/-- The reals behind one vector. -/
abbrev Reals := Fin 129 → ℝ × ℝ
def words (w : Reals) : Fin 129 → Words := fun j => word (w j)
def InUnit (w : Reals) : Prop := ∀ j, w j ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
/-- The length of vector `t`. It reads the pairs `j` with `2 j < len t`. -/
def len (t : Fin 257) : ℕ := 257 - t
/-- Uniform reals, where the pairs that the vector does not read are already kept. -/
def base (t : Fin 257) : Measure Reals := Measure.pi fun j => if 2 * j.val < len t then unit else unit[|big]
/-- The exact vector. -/
def ideal (t : Fin 257) (w : Reals) : Vec 257 := WithLp.toLp 2 fun i =>
  if t ≤ i then let g := normals (w ⟨(i - t) / 2, by omega⟩); if (i.val - t) % 2 = 0 then g.1 else g.2 else 0
/-- The relative error of a norm near its lower limit. -/
def slack : ℝ := 2.2 / 2 ^ 29
def keptSet (t : Fin 257) : Set Reals := {w | Kept t (words w)}
def wide (t : Fin 257) : Set Reals := {w | √(len t) / 2 * (1 - slack) ≤ ‖ideal t w‖}
/-- The computed vectors of the reals. -/
def computed (ω : Fin 257 → Reals) : Squares.Vectors := vectors fun t => words (ω t)
/-- The exact mirror, with the computed sign. -/
def mirror' (ω : Fin 257 → Reals) (t : Fin 257) : Vec 257 :=
  ideal t (ω t) + EuclideanSpace.single t ((computed ω).sign t * ‖ideal t (ω t)‖)
/-- The rotation behind the words. -/
def rot (ω : Fin 257 → Reals) : Vec 257 ≃ₗᵢ[ℝ] Vec 257 :=
  (List.finRange 257).foldr (fun t O => O.trans (ℝ ∙ mirror' ω t)ᗮ.reflection)
    (.piLpCongrRight 2 fun t => if (computed ω).sign t = 1 then .neg ℝ else .refl ℝ ℝ)
/-- The root of the error of a squared radius near zero. -/
def root : ℝ := 0.57 / 2 ^ 20
/-- The error of a radius near zero. -/
def gap (u : ℝ × ℝ) : ℝ := root * min 1 (root / ray u)
/-- What these errors add to reflection `t`. -/
def weight (t : Fin 257) (w : Reals) : ℝ := if 3 ≤ len t then 2.83 / √(len t) * ∑ j with 2 * j.val < len t, gap (w j) else 0

/-- The programs for one pair. -/
def PairErr : Prop := ∀ u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, u ∈ big → 0 < ray u ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 7.1 ∧
  |r - ray u| ≤ gap u + 2⁻¹ ^ 41 + 2⁻¹ ^ 32 * ray u ∧ |r ^ 2 - ray u ^ 2| ≤ 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * ray u ^ 2 ∧
  |(pair (word u)).1 / 2 ^ 48 - r * cos (2 * π * u.2)| ≤ 2⁻¹ ^ 40 ∧ |(pair (word u)).2 / 2 ^ 48 - r * sin (2 * π * u.2)| ≤ 2⁻¹ ^ 40
/-- The words are uniform. -/
def WordLaw : Prop := IsProbabilityMeasure unit ∧ Measurable word ∧ unit.map word = (Common.unif Words).toMeasure ∧
  unit bigᶜ = 2⁻¹ ^ 36 ∧ ∀ t, IsProbabilityMeasure (base t) ∧ ∀ᵐ w ∂base t, InUnit w
/-- The exact vector is standard normal on the places from `t` on. -/
def IdealLaw : Prop := ∀ t, Measurable (ideal t) ∧ (base t).map (fun w => ‖ideal t w‖) = chiLaw (len t) ∧
  ∀ Q : Vec 257 ≃ₗᵢ[ℝ] Vec 257, (∀ i < t, Q (EuclideanSpace.single i 1) = EuclideanSpace.single i 1) →
    ((base t).map (ideal t)).map Q = (base t).map (ideal t)
/-- The kept words have their distribution. -/
def KeptLaw : Prop := ∀ t, base t (keptSet t) ≠ 0 → ((base t)[|keptSet t]).map words = (kept t).toMeasure
/-- The rotation behind the words is exact. -/
def RotExact : Prop := Exact (Fin 257 → Reals) (Measure.pi fun t => (base t)[|wide t]) rot
/-- The rule on norms, in the exact vector. -/
def Rule : Prop := ∀ t w, InUnit w → (w ∈ keptSet t → w ∈ wide t) ∧
  ((∀ j, w j ∈ big) → √(len t) / 2 * (1 + slack) ≤ ‖ideal t w‖ → w ∈ keptSet t) ∧
  ((∀ j, w j ∈ big) → (∑ i, (vector t (words w) i : ℝ) ^ 2) / 2 ^ 56 ≤ ∑ j with 2 * j.val < len t, ray (w j) ^ 2 + 1 / 300)
/-- One computed reflection lies near the exact one. -/
def MirrorErr : Prop := ∀ (ω : Fin 257 → Reals) t, InUnit (ω t) → ω t ∈ keptSet t → ∀ v,
  ‖(ℝ ∙ Relation.real ((computed ω).mirror t))ᗮ.reflection v - (ℝ ∙ mirror' ω t)ᗮ.reflection v‖ ≤
    (weight t (ω t) + (6.05 + 2.83 / √(len t)) / 2 ^ 29) * ‖v‖
/-- The price of the two rules. -/
def Factor : Prop := (∀ t, base t (keptSet t) ≠ 0) ∧
  (Measure.pi fun t => (base t)[|keptSet t]) ≤ ENNReal.ofReal (1 + 2 ^ (-21.5 : ℝ)) • (Measure.pi fun t => (base t)[|wide t]) ∧
  (Measure.pi fun t => (base t)[|keptSet t]) ≤ (8 : ℝ≥0∞) • Measure.pi base
/-- The errors of radii near zero rarely add up. -/
def NearZero : Prop := Measure.pi base {ω | 4.5 / 10 ^ 6 < ∑ t, weight t (ω t)} ≤ 2⁻¹ ^ 173
/-- The squared radii rarely have a large sum. -/
def LargeSum : Prop := Measure.pi base {ω | 37599 ≤ ∑ t, ∑ j with 2 * j.val < len t, ray (ω t j) ^ 2} ≤ 2⁻¹ ^ 183

end Pingo.Scores.Twist
