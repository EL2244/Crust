import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.KeyCheck
-- A copy of `Pingo.Squares.Statement.Programs`, cut to what is used here, with no constant changed.
/-! # The computed rotation lies near the exact one

This is a step of the proof of `Game.SpecNearHaar`, and no claim of Glaze reads it, while those of `Ml87/Pingo` do. The vectors have 28 bits after the point, `/` rounds down and `tdiv` cuts toward zero. -/
noncomputable section
namespace Pingo.Squares
open Finset Common Relation

/-! ## The rotation -/

/-- The kept vectors `x_t` of a rotation. Vector `t` is read at the places `t, …, 256`. -/
structure Vectors where
  x : Fin 257 → Fin 257 → ℤ

namespace Vectors
variable (T : Vectors)

/-- `x_t`, filled with zeros below place `t`. -/
def part (t i : Fin 257) : ℤ := if t ≤ i then T.x t i else 0
/-- `‖x_t‖²`. -/
def square (t : Fin 257) : ℤ := ∑ i, T.part t i ^ 2
/-- `s_t`, the sign of the first entry. -/
def sign (t : Fin 257) : ℤ := if 0 ≤ T.x t t then 1 else -1
/-- `v_t = x_t + s_t ⌊‖x_t‖⌉ e`, where `e` is the unit vector at place `t`. -/
def mirror (t i : Fin 257) : ℤ := T.part t i + if i = t then T.sign t * ((isqrt (4 * T.square t) + 1) / 2) else 0
/-- The rule on lengths: a vector of `m` entries has a norm of at least `√m/2`. -/
def Long : Prop := ∀ t : Fin 257, (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * T.square t
/-- The vectors are too long in sum. Pingo tests for this event, and Glaze pays its chance (`Scores.VoidIsRare`). -/
def Void : Prop := 37600 * 2 ^ 56 ≤ ∑ t, T.square t

/-- The exact rotation `O`: the signs `-s_t`, then the reflections in `v₂₅₆, …, v₀`. -/
def turn : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257 :=
  (List.finRange 257).foldr (fun t O => O.trans (ℝ ∙ real (T.mirror t))ᗮ.reflection)
    (.piLpCongrRight 2 fun t => if T.sign t = 1 then .neg ℝ else .refl ℝ ℝ)

/-- `w_t = ⌊v_t/2³⌉`. -/
def eighth (t i : Fin 257) : ℤ := (T.mirror t i + 4) / 8

/-- One reflection of a column, in `w_t`. -/
def reflect (t : Fin 257) (col : Fin 257 → ℤ) (i : Fin 257) : ℤ :=
  col i - ((2 ^ 21 * ∑ k, T.eighth t k * col k).tdiv (∑ k, T.eighth t k ^ 2) * T.eighth t i + 2 ^ 19) / 2 ^ 20

/-- Column `j` of `O°` at 40 bits: the reflections in `w_j, …, w₀`. -/
def column (j : Fin 257) : Fin 257 → ℤ :=
  (List.finRange 257).foldr (fun t col => if t ≤ j then T.reflect t col else col) fun i => if i = j then -T.sign j * 2 ^ 40 else 0
end Vectors

/-- If each vector keeps the rule on lengths and the rotation is not void, `O°` lies within `2^(-16.2)` of `O` in operator norm. -/
def MatrixIsNear : Prop := ∀ T : Vectors, T.Long → ¬T.Void →
  ∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ j, (T.column j i : ℝ) / 2 ^ 40 * v j) - T.turn v‖ ≤ 2 ^ (-16.2 : ℝ) * ‖v‖

end Pingo.Squares
