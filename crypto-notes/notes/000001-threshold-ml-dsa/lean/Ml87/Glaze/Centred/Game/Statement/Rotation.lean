import Ml87.Glaze.Centred.Game.Statement.Attempt
import Glaze.Statement.Forced
-- A copy of `Glaze.Centred.Game.Statement.Rotation` at the constants of ML-DSA-87.
/-! # Glaze: the rotation of the toss

The claims over the ideal check and over the pool hold for every `Rotation`, and those on the argument for each one whose rounded matrices
have a bounded norm (`Statement/Whole`). The figures of `Chances` read a rotation through three facts (`NearHaar`), which follow from lemma R of proofs/glaze.md
and the paragraph on the relation in integers. These facts speak of words and matrices only. The Haar matrix and the
uniform reals that the proof places behind the words do not occur, and neither does the cost of a draw.

`Rotation.spec` holds the programs for normal values and for the rotation in section 4 of specs/glaze.md. The last rounding is
`Twist.rounded`. A word holds the pairs of 64-bit values that the stream keeps. Each vector has 129 pairs here, and a shorter vector
reads the first ones only. The step from kept pairs to a stream of bytes with its second draws is Lemma 7 of proofs/glaze-calls.md. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Finset Classical
open scoped RealInnerProductSpace ENNReal

/-- `O° y`, the matrix of the relation before its last rounding, on the real scale. -/
def Rotation.mean (R : Rotation) (ω : R.Word) (y : Vec 257) : Vec 257 :=
  WithLp.toLp 2 fun i => ∑ j, (R.computed ω i j : ℝ) / 2 ^ 40 * y j
/-- What the figures ask of a rotation. -/
structure Rotation.NearHaar (R : Rotation) : Prop where
  /-- `O°` stretches no vector by more than `1 + 2⁻¹⁶`, for every word. -/
  norm : ∀ ω ∈ R.law.support, ∀ y, ‖R.mean ω y‖ ≤ (1 + 2⁻¹ ^ 16) * ‖y‖
  /-- `O°` lies near the exact rotation `O`, but for words of chance `2^(-169.9)`. -/
  near : R.law.toOuterMeasure {ω | ∃ y, 2 ^ (-16.2 : ℝ) * ‖y‖ < ‖R.mean ω y - R.exact ω y‖} ≤ 2 ^ (-169.9 : ℝ)
  /-- For unit vectors that are fixed before the toss, `⟨k, O° a⟩` has at most the upper tail of one coordinate of a uniform unit vector, up to
  a shift, a factor and a small chance. The lower tail is the case `-k`. -/
  tails : ∀ k a : Vec 257, ‖k‖ = 1 → ‖a‖ = 1 → ∀ x : ℝ, R.law.toOuterMeasure {ω | x ≤ ⟪k, R.mean ω a⟫} ≤
    (1 + 2 ^ (-21.5 : ℝ)) * projLaw 256 1 (Set.Ici (x - 2.1 / 10 ^ 5)) + 2 ^ (-169.9 : ℝ)

/-! ## The programs of the specification -/
namespace Spec
/-- The product with 48 bits after the point. -/
def times (a b : ℤ) : ℤ := (a * b + 2 ^ 47) / 2 ^ 48
/-- `ln(x/2⁶⁴)`. -/
def lnf (x : ℕ) : ℤ :=
  let e := x.log2; let m : ℤ := (x * 2 ^ 48 / 2 ^ e : ℕ); let t := (m - 2 ^ 48) * 2 ^ 48 / (m + 2 ^ 48)
  let s := (List.range 16).foldl (fun (s, u) (i : ℕ) => (s + u.tdiv (2 * i + 1), times u (times t t))) ((0, t) : ℤ × ℤ)
  2 * s.1 + (e - 64) * 195103586505167
/-- Cosine and sine of `2π v/2⁴⁸`. -/
def cossin (v : ℕ) : ℤ × ℤ :=
  let o := v / 2 ^ 45; let w : ℤ := if o % 2 = 1 then 2 ^ 45 - (v % 2 ^ 45 : ℕ) else (v % 2 ^ 45 : ℕ); let a := times w 1768559438007110
  let r := (List.range' 1 8).foldl (fun (c, s, tc, ts) (j : ℕ) =>
    let tc := (-times tc (times a a)).tdiv ((2 * j - 1) * (2 * j)); let ts := (-times ts (times a a)).tdiv (2 * j * (2 * j + 1))
    (c + tc, s + ts, tc, ts)) ((2 ^ 48, a, 2 ^ 48, a) : ℤ × ℤ × ℤ × ℤ)
  let (c, s) := if o % 2 = 1 then (r.2.1, r.1) else (r.1, r.2.1)
  match o / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)
/-- Two words of 64 bits. -/
abbrev Words := Fin (2 ^ 64) × Fin (2 ^ 64)
/-- Two normal values by the method of Box and Muller. -/
def pair (x : Words) : ℤ × ℤ :=
  let r := (-2 * lnf (x.1.val + 1) * 2 ^ 48).sqrt; let y := cossin (x.2.val / 2 ^ 16)
  (times r y.1, times r y.2)
/-- The vector `x_t`, with 28 bits after the point, on the coordinates from `t` on. -/
def vector (t : Fin 257) (w : Fin 129 → Words) (i : Fin 257) : ℤ :=
  if t ≤ i then let g := pair (w ⟨(i - t) / 2, by omega⟩); ((if (i.val - t) % 2 = 0 then g.1 else g.2) + 2 ^ 19) / 2 ^ 20 else 0
/-- The pairs of vector `t`. A pair is drawn again while its first word is small, and the vector while its norm is small. -/
def kept (t : Fin 257) : PMF (Fin 129 → Words) :=
  given (each 129 fun _ => given (Common.unif Words) fun x => 2 ^ 28 ≤ x.1.val) fun w => (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2
variable (ω : Fin 257 → Fin 129 → Words) (t : Fin 257)
def sign : ℤ := if 0 ≤ vector t (ω t) t then 1 else -1
/-- `v_t`. -/
def mirror (i : Fin 257) : ℤ := vector t (ω t) i + if i = t then sign ω t * (((4 * ∑ i, vector t (ω t) i ^ 2).sqrt + 1) / 2) else 0
/-- `O = H₀ H₁ ⋯ H₂₅₆ diag(-s₀, …, -s₂₅₆)`, where `H_t` reflects `v_t` to its negative. -/
def exact : Vec 257 ≃ₗᵢ[ℝ] Vec 257 :=
  (List.finRange 257).foldr (fun t O => O.trans (ℝ ∙ (WithLp.toLp 2 fun i => (mirror ω t i : ℝ) : Vec 257))ᗮ.reflection)
    (.piLpCongrRight 2 fun t => if sign ω t = 1 then .neg ℝ else .refl ℝ ℝ)
/-- One reflection of a column, in `w_t = ⌊v_t/8⌉`. -/
def reflect (col : Fin 257 → ℤ) : Fin 257 → ℤ :=
  let w i := (mirror ω t i + 4) / 8; let a := (2 * (∑ i, w i * col i) * 2 ^ 20).tdiv (∑ i, w i ^ 2)
  fun i => col i - (a * w i + 2 ^ 19) / 2 ^ 20
/-- Column `j` of `2⁴⁰ O°`. -/
def column (j : Fin 257) : Fin 257 → ℤ :=
  (List.finRange 257).foldr (fun t col => if t ≤ j then reflect ω t col else col) fun i => if i = j then -sign ω j * 2 ^ 40 else 0
end Spec
/-- The rotation of the specification. -/
def Rotation.spec : Rotation := ⟨_, indep Spec.kept, Spec.exact, fun ω i j => Spec.column ω j i⟩

/-- **Three consequences of lemma R.** The programs of the specification give a rotation that is near Haar. -/
def SpecNearHaar : Prop := Rotation.spec.NearHaar

end Glaze.Game
