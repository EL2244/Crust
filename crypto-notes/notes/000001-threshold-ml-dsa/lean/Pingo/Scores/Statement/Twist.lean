import Pingo.Scores.Statement.Meets
import Pingo.Squares.Statement.Programs
import Pingo.Statement.Claim
import Glaze.Game.Statement.Rotation

/-! # The printed program under the label twist (Glaze's lemma R)

A string gives a shift and 257 vectors of normal values, by an integer program for the method of Box and Muller. The rotation is
the product of the reflections and signs that these vectors give. `Coupling` is the lemma on computed rotations: behind the words lie reals, the
reals give a rotation that sends each unit vector to a uniform one, and the computed rotation lies near it but for a rare
string. `Printed` says that the program meets the two premises that the theorem on forgery puts on strings.

**Model.** A string is the first word and the words that the loops of the program keep. A stream of uniform words gives a
uniform string of this kind, since each loop draws again until it keeps. Each vector has 129 pairs of words, and a shorter
vector reads the first ones only. The map from the four streams of the hash to such a string is no claim here. The programs are those of `Glaze.Game.Spec` and `Squares.Vectors`.

**Departures.** Lemma R of `proofs/glaze.md` shows that the rotation behind the words is Haar, and the distance `2^(-17.1)`. Here it is `Exact`, which is
all that lemma 8 (b) reads, and the distance is `2⁻¹⁷`, which the margin of the relation covers too. `Coupling` does not give the program that draws strings for a given
rotation, which `proofs/glaze.md` gives after Lemma R and the simulator of `proofs/pingo.md` uses for the tilted draw. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze.Game.Spec
open Common
open scoped ENNReal

/-- The pairs of words of all vectors. -/
abbrev Stream := Fin 257 → Fin 129 → Words

/-- The two rules that keep the words of vector `t`: no first word is small, and the vector is long. -/
def Kept (t : Fin 257) (w : Fin 129 → Words) : Prop :=
  (∀ j, 2 ^ 28 ≤ (w j).1.val) ∧ (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2

/-- The words that the loops keep. -/
abbrev KeptWords := {ω : Stream // ∀ t, Kept t (ω t)}

/-- The kept vectors at 28 bits. -/
def vectors (ω : Stream) : Squares.Vectors := ⟨fun t => vector t (ω t)⟩

/-- The program Twist: the shift from the low 32 bits of the first word, the rotation, its integer matrix and the test for a void
rotation. -/
def printed [Nonempty KeptWords] : Twists where
  W := Fin (2 ^ 64) × KeptWords
  finite := .ofFinite _
  shift w := (w.1.val % 2 ^ 32 : ℕ)
  turn w := (vectors w.2).turn
  matrix w := (vectors w.2).matrix
  void w := (vectors w.2).Void

/-- **Lemma R.** The kept words have a joint distribution `p` with hidden reals. The reals have at most `1 + 2^(-21.5)` times a
distribution under which their rotation is exact. Except with chance `2⁻¹⁷⁰` the computed rotation lies within `2⁻¹⁷` of this one in
operator norm. -/
def Coupling : Prop := ∃ (T : Type) (_ : MeasurableSpace T) (τ : Measure T) (rot : T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257)
  (p : Measure (T × Stream)), Exact T τ rot ∧ IsProbabilityMeasure p ∧ p.map Prod.snd = (indep kept).toMeasure ∧
  p.map Prod.fst ≤ ENNReal.ofReal (1 + 2 ^ (-21.5 : ℝ)) • τ ∧
  p {y | ∃ v, 2⁻¹ ^ 17 * ‖v‖ < ‖(vectors y.2).turn v - rot y.1 v‖} ≤ 2⁻¹ ^ 170

/-- **A rotation is void with chance at most `2⁻¹⁸⁰`.** -/
def RareVoid : Prop := (indep kept).toOuterMeasure {ω | (vectors ω).Void} ≤ 2⁻¹ ^ 180

/-- **The printed program meets the premises on strings.** -/
def Printed : Prop := Nonempty KeptWords ∧ ∀ [Nonempty KeptWords],
  printed.Fit ∧ Rotations printed (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ))

end Pingo.Scores
