import Pingo.Squares.Statement.Entries

/-! # Pingo: the printed programs meet the premises of lemma B

Lemma B asks precisions of the programs for the direction, the radius, the latent and the score, and it asks that the integer
matrix of the relation lie near the exact rotation. This file writes these programs out and claims that they meet both
demands (`Accurate`, `MatrixNear`). So the lemma holds for the printed programs with no premise on precision (`Printed`).

**Model.** Each program is a function on integers of the words that its loops keep, where `/` rounds down and `tdiv` cuts toward
zero. The claims hold for all such words, so their distributions are not read. The rotation starts from its 257 kept vectors
at 28 bits. How a string gives these vectors is left out, apart from the rule on their lengths, which a second draw enforces.
A reflection that `proofs/pingo-fixed.md` applies to the places `t, …, 256` is applied to all places here, with a vector that is zero
below `t`, and it leaves the places below `t` as they are. The nonce and the test that keeps a radius are not written, since the
lemma does not read them. The claims on forgery under the programs (`Pingo/Statement/Programs`) read `Accurate`, and no claim reads `Printed`.

**Premises.** The rotation is not void, and `MatrixNear` and `Printed` also take the rule on lengths (`Vectors.Long`). `Printed` keeps the premises `Tuned`,
`Ceilings` and `‖κ c‖ ≤ B̃` of lemma B. -/
noncomputable section
namespace Pingo.Squares
open Finset Common Coin Relation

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
/-- `v_t = x_t + s_t ⌊‖x_t‖⌉ e₁`. -/
def mirror (t i : Fin 257) : ℤ := T.part t i + if i = t then T.sign t * ((isqrt (4 * T.square t) + 1) / 2) else 0
/-- The rule on lengths: a vector of `m` entries has a norm of at least `√m/2`. -/
def Long : Prop := ∀ t : Fin 257, (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * T.square t
/-- The test for a void rotation. -/
def Void : Prop := 37600 * 2 ^ 56 ≤ ∑ t, T.square t

/-- The exact rotation `O`: the signs `-s_t`, then the reflections in `v₂₅₆, …, v₀`. -/
def turn : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257 :=
  (List.finRange 257).foldr (fun t O => O.trans (ℝ ∙ real (T.mirror t))ᗮ.reflection)
    (.piLpCongrRight 2 fun t => if T.sign t = 1 then .neg ℝ else .refl ℝ ℝ)

/-- Line 3 of `Latent`: the same steps on a vector of integers. -/
def turned (hat : Fin 257 → ℤ) : Fin 257 → ℤ :=
  (List.finRange 257).foldr (fun t y i =>
    y i - ((2 ^ 41 * ∑ j, T.mirror t j * y j).tdiv (∑ j, T.mirror t j ^ 2) * T.mirror t i + 2 ^ 39) / 2 ^ 40)
    fun i => -T.sign i * hat i

/-- `w_t = ⌊v_t/2³⌉`. -/
def eighth (t i : Fin 257) : ℤ := (T.mirror t i + 4) / 8

/-- One reflection of a column, in `w_t`. -/
def reflect (t : Fin 257) (col : Fin 257 → ℤ) (i : Fin 257) : ℤ :=
  col i - ((2 ^ 21 * ∑ k, T.eighth t k * col k).tdiv (∑ k, T.eighth t k ^ 2) * T.eighth t i + 2 ^ 19) / 2 ^ 20

/-- Column `j` of `O°` at 40 bits: the reflections in `w_j, …, w₀`. -/
def column (j : Fin 257) : Fin 257 → ℤ :=
  (List.finRange 257).foldr (fun t col => if t ≤ j then T.reflect t col else col) fun i => if i = j then -T.sign j * 2 ^ 40 else 0

/-- `Õ`, at 24 bits, by row and column. -/
def matrix (i j : Fin 257) : ℤ := (T.column j i + 2 ^ 15) / 2 ^ 16
end Vectors

/-! ## The private draws -/

/-- The words that the loops of an attempt keep: the sorted values `s₀, …, s₁₂₉` and the pairs of `Direction`, `u`, the word of the
radius and the three words of the score, with `κ` and the bit sums. -/
structure Words where
  s : Fin 130 → ℤ
  x : Fin 129 → ℤ
  y : Fin 129 → ℤ
  u : ℤ
  word : ℤ
  u₁ : ℤ
  u₂ : ℤ
  u₃ : ℤ
  kappa : Fin 128 → ℤ
  sums : Fin 13 → ℤ

/-- `LO_l`. -/
def lowEnd (q : ℕ → ℝ) (l : ℕ) : ℤ := if l = 0 then 8 * 2 ^ 112 else ⌈2 ^ 112 * q (l - 1)⌉
/-- `HI_l`. -/
def highEnd (q : ℕ → ℝ) (l : ℕ) : ℤ := ⌊2 ^ 112 * q l⌋

namespace Words
variable (w : Words) (r : Row) (P : Public) (T : Vectors) (q : ℕ → ℝ)

/-- The tests of lines 1 and 2 of `Direction`, and the ranges of the other words. -/
structure Kept : Prop where
  sorted : Monotone w.s ∧ w.s 0 = 0 ∧ w.s 129 = 2 ^ 192 ∧ w.s 129 - w.s 128 ≤ 2 ^ 191
  ring : ∀ j, 2 ^ 204 + 2 ^ 106 ≤ w.x j ^ 2 + w.y j ^ 2 ∧ w.x j ^ 2 + w.y j ^ 2 ≤ 2 ^ 208 - 2 ^ 106
  u : 0 ≤ w.u ∧ w.u < 2 ^ 32
  word : 0 ≤ w.word ∧ w.word < 2 ^ 128
  dither : (0 ≤ w.u₁ ∧ w.u₁ < 2 ^ 70) ∧ 0 ≤ w.u₂ ∧ w.u₂ < 2 ^ 70

/-- Line 2 of `Direction`: a value `c` of pair `j`, scaled to the root of gap `j`. -/
def scaled (j : Fin 129) (c : ℤ) : ℤ := c * isqrt (w.s j.succ - w.s j.castSucc) / (isqrt (w.x j ^ 2 + w.y j ^ 2) * 2 ^ 16)
/-- `z₀, …, z₂₅₆`. -/
def z (t : Fin 257) : ℤ :=
  let j : Fin 129 := ⟨t / 2, by omega⟩
  w.scaled j (if t.val % 2 = 0 then w.x j else w.y j)
/-- Line 3 of `Direction`: the direction at 80 bits. -/
def hat (t : Fin 257) : ℤ := w.z t * (2 ^ 192 / isqrt ((∑ i, w.z i ^ 2) * 2 ^ 32)) / 2 ^ 96
/-- Lines 1 and 2 of `Latent`: the radius at 112 bits, from the word of the try that is kept. -/
def rho : ℤ :=
  let l := Scores.shell (Scores.rank w.u P.shift)
  lowEnd q l + (highEnd q l - lowEnd q l) * w.word / 2 ^ 128
/-- Line 4 of `Latent`: the latent at 80 bits. -/
def g (t : Fin 257) : ℤ := w.rho P q * T.turned w.hat t / 2 ^ 112
/-- `κ c`. -/
def kc : Fin 256 → ℤ := spin P.c (whole w.kappa)
/-- Line 1 of `Score`. -/
def X : ℤ :=
  -(((∑ k, w.kc P k * w.g P T q k.castSucc) * 2 ^ 64 +
    isqrt ((r.Bt ^ 2 - ∑ k, w.kc P k ^ 2) * 2 ^ 128) * w.g P T q (Fin.last 256)) / 2 ^ 78) - round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta)
/-- The values that lemma B reads. -/
def draws : Draws :=
  ⟨w.kappa, w.hat, w.u, w.rho P q, (2 ^ 80 : ℝ)⁻¹ • real (w.g P T q), w.X r P T q, w.u₁, w.u₂, w.u₃, w.sums⟩
end Words

/-! ## Claims -/

/-- **The matrix lies near the rotation.** If the vectors meet the rule on lengths and the rotation is not void, `O°` lies within `2^(-16.2)` of `O` in operator norm, and
`2⁻²⁴ Õ` within `2.1 · 10⁻⁵`. -/
def MatrixNear : Prop := ∀ T : Vectors, T.Long → ¬T.Void →
  (∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ j, (T.column j i : ℝ) / 2 ^ 40 * v j) - T.turn v‖ ≤ 2 ^ (-16.2 : ℝ) * ‖v‖) ∧
  Near close T.matrix T.turn

/-- **The programs have the precisions that lemma B asks.** -/
def Accurate : Prop := ∀ (r : Row) (P : Public) (T : Vectors) (q : ℕ → ℝ) (w : Words), Ceilings q → ¬T.Void → w.Kept →
  ∑ k, w.kc P k ^ 2 ≤ r.Bt ^ 2 → (w.draws r P T q).Precise r P T.turn q

/-- **Lemma B for the printed programs.** Take a rotation that meets the rule on lengths and is not void, with its matrix, a shift of 32 bits, any kept words,
and the score that the programs give, sent less its mask. Except with chance `2⁻¹⁵⁹` over the coins that round `a`, the program
returns entries, and these meet all equations and the bounds of the table. -/
def Printed : Prop := ∀ (r : Row) (P : Public) (T : Vectors) (q : ℕ → ℝ) (w : Words) (known : Fin 13 → ℤ),
  Tuned r → Ceilings q → T.Long → ¬T.Void → P.matrix = T.matrix → 0 ≤ P.shift ∧ P.shift < 2 ^ 32 → w.Kept →
  ∑ k, w.kc P k ^ 2 ≤ r.Bt ^ 2 → Known known w.sums →
  P.sent = shown (scored (w.X r P T q) w.u₁ w.u₂ w.u₃) (∑ l : Fin 13, 2 ^ l.val * (w.sums l % 2) : ℤ) →
  (direction w.hat).toOuterMeasure
    {a | ¬∃ s, ((w.draws r P T q).secrets a).entries r P = some s ∧ Holds r P s ∧ Table known s} ≤ 2⁻¹ ^ 159

end Pingo.Squares
