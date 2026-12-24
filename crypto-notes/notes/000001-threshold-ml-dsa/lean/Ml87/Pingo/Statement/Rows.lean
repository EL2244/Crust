import Ml87.Pingo.Statement.Base.Cheaters
/-! # The 28 rows, and the test on a row

A row is a `Coin.Row` with the bits `b` of a cell. The inputs and the derived numbers are written out. Four sets, the two
planes, pairs with a triangle and teams are of the kind `family`, since only listed sets can be active. `Z` and the tail at 7.3 nats are `rowZ` and `rowTail` of
`Statement/Base/Cheaters`, as in `Pingo/Scores/Statement/Cheaters`,
which read `B`, `T'`, `f`, `Λ` and `n_E`. No claim here reads attempts, bytes or the rate of the key check.

**The tail.** Chernoff's bound gives `2⁻²¹⁵` on 27 rows, and `2⁻²⁰²` on the 1-bit key at 17 of 25. -/
noncomputable section
namespace Ml87.Pingo
open _root_.Pingo Common Coin

/-- The rows, each with its `b`. The columns are those of `Coin.Row`, in order. The first eleven are on stock pieces, and the others on a ramp. -/
def rows : List (Row × ℕ) := [
  (⟨.family, 5, 5, 2, 3, 102500, 19750, 659, 108, 12, 398767, 399, 2615, 5376, 7396798199876433182, 14330817238501870157, 50⟩, 9),
  (⟨.family, 5, 7, 2, 3, 100000, 19750, 753, 123, 13, 455647, 455, 2671, 5632, 9657448007339522210, 15054482648225525677, 50⟩, 9),
  (⟨.family, 5, 9, 2, 3, 102500, 20000, 837, 137, 13, 506477, 506, 2722, 5632, 11932317602599409604, 15701175910817885208, 50⟩, 10),
  (⟨.covering, 7, 10, 3, 7, 107500, 20250, 651, 162, 14, 393926, 599, 2815, 5632, 7218295226756841795, 14269226798127886044, 51⟩, 10),
  (⟨.covering, 9, 13, 4, 9, 105000, 20750, 758, 214, 15, 458673, 791, 3007, 5888, 9786146212937343136, 15092981444460120994, 52⟩, 11),
  (⟨.family, 9, 9, 4, 5, 105000, 20250, 780, 165, 14, 471985, 610, 2826, 5632, 10362433145780712272, 15262345613486866815, 52⟩, 10),
  (⟨.family, 13, 13, 6, 7, 110000, 21000, 902, 227, 16, 545809, 839, 3055, 5888, 13857558910108540193, 16201583925853940393, 54⟩, 10),
  (⟨.family, 17, 17, 8, 9, 110000, 21500, 971, 277, 17, 587561, 1024, 3240, 6144, 16058732761196473754, 16732780799742513974, 56⟩, 11),
  (⟨.family, 17, 18, 8, 9, 110000, 21250, 877, 250, 16, 530681, 924, 3140, 5888, 13100034095213543230, 16009115390018858454, 56⟩, 11),
  (⟨.family, 17, 25, 8, 9, 110000, 21500, 867, 248, 16, 524630, 916, 3132, 5888, 12802995442583685009, 15932130520218615142, 56⟩, 11),
  (⟨.family, 17, 27, 8, 9, 110000, 21250, 877, 250, 16, 530681, 924, 3140, 5888, 13100034095213543230, 16009115390018858454, 56⟩, 11),
  (⟨.ramp, 9, 13, 4, 9, 105000, 20500, 665, 188, 14, 402398, 695, 2911, 5888, 7532115575223580120, 14377013249449595073, 52⟩, 11),
  (⟨.ramp, 13, 19, 6, 13, 105000, 21000, 685, 233, 16, 414500, 861, 3077, 5888, 7991980546319353633, 14530982989050081695, 54⟩, 11),
  (⟨.ramp, 17, 25, 8, 17, 110000, 21500, 697, 272, 17, 421761, 1005, 3221, 6144, 8274431879196818606, 14623362288276584205, 56⟩, 11),
  (⟨.ramp, 9, 13, 4, 9, 110000, 21000, 810, 229, 16, 490139, 846, 3062, 5888, 11174905753145418070, 15493312945556544071, 52⟩, 11),
  (⟨.ramp, 13, 19, 6, 13, 112500, 21500, 834, 284, 17, 504661, 1049, 3265, 6144, 11846903098343872035, 15678071544009549089, 54⟩, 11),
  (⟨.ramp, 17, 25, 8, 17, 112500, 22250, 841, 328, 18, 508897, 1212, 3428, 6400, 12046617740092237250, 15731964769670403604, 56⟩, 11),
  (⟨.ramp, 9, 13, 4, 9, 110000, 21500, 961, 271, 17, 581510, 1001, 3217, 6144, 15729674052750678173, 16655795929942270662, 52⟩, 11),
  (⟨.ramp, 13, 19, 6, 13, 112500, 22250, 979, 332, 18, 592402, 1227, 3443, 6400, 16324443324644255445, 16794371240116498087, 54⟩, 11),
  (⟨.ramp, 17, 25, 8, 17, 112500, 22500, 1011, 393, 20, 611766, 1452, 3668, 6656, 17409088038981191037, 17040733001612434541, 56⟩, 11),
  (⟨.ramp, 7, 10, 3, 4, 110000, 19750, 639, 121, 13, 386665, 447, 2663, 5632, 6954646714650988167, 14176847498901383534, 51⟩, 10),
  (⟨.ramp, 9, 13, 4, 7, 112500, 19250, 475, 119, 13, 287427, 440, 2656, 5632, 3842912289793779185, 12914275277907077513, 52⟩, 10),
  (⟨.ramp, 13, 19, 6, 13, 107500, 20000, 382, 131, 13, 231152, 484, 2700, 5632, 2485424981459198748, 12198307082896551591, 54⟩, 10),
  (⟨.ramp, 17, 25, 8, 17, 112500, 19750, 374, 147, 13, 226311, 543, 2759, 5632, 2382410945013553795, 12136716642522567478, 56⟩, 11),
  (⟨.ramp, 7, 10, 3, 4, 102500, 19250, 435, 82, 11, 263222, 303, 2519, 5376, 3222921425453297576, 12606323076037156945, 51⟩, 10),
  (⟨.ramp, 9, 13, 4, 7, 102500, 19250, 320, 80, 11, 193635, 296, 2512, 5376, 1744106770625813826, 11720990711999885203, 52⟩, 10),
  (⟨.ramp, 13, 19, 6, 13, 105000, 19250, 246, 84, 12, 148857, 311, 2527, 5376, 1030727522239478196, 11151295041876716306, 54⟩, 11),
  (⟨.ramp, 17, 25, 8, 17, 102500, 19250, 258, 101, 12, 156118, 374, 2590, 5376, 1133734352935044389, 11243674341103218815, 56⟩, 11)]

/-- `V₁ = ⌊d₁²/T'⌋` and `V₂ = ⌊d₂²/T'⌋ - ⌈4^(23 - b)/12⌉`. -/
def variances (r : Row) (b : ℕ) : ℕ × ℕ := (r.dev1 ^ 2 / r.active, r.dev2 ^ 2 / r.active - (4 ^ (23 - b) + 11) / 12)

/-- The derived numbers are the values of their formulas, as in `Coin.Row.Values`. The word for the last case is a multiple of 256 nearest to
`2¹² - 128 + (v₀ + v₁)/2`, and on the 1-bit key at 17 of 25 the larger of two such multiples. -/
structure Derived (r : Row) : Prop where
  Bt : (r.Bt : ℤ) = ⌊varpi * r.B⌋
  v0 : (r.v0 : ℤ) = ⌈r.level / delta⌉
  v1 : (r.v1 : ℤ) = ⌈(r.level + 6) / delta⌉
  far : r.far = 256 * ((r.v0 + r.v1 + 8192) / 512)
  nearest : 256 ∣ r.far ∧ |(r.far : ℝ) - (2 ^ 12 - 128 + (r.v0 + r.v1) / 2)| ≤ 128
  half : (r.half : ℤ) = round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  theta : (r.theta : ℤ) = ⌊2 ^ 63 / delta * (delta + 0.0226 * (r.Bt / varpi) + 1 / 10 ^ 5)⌋
  extra : 44 ≤ r.extra ∧ IsLeast {e | 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ e} (r.extra - 44)
  length : ∀ m : ℕ, IsLeast {b : ℕ | 9 * 2.86 * (2 : ℝ) ^ (m + 43) * √r.sets + 2 ^ (m + 4) ≤ 2 ^ b / 2} (m + r.extra)

/-- The ranges of a row: `T = 2 f + 1 ≤ 17`, `B` from 0.024 to 0.102, `n_E ≤ 21`, a word `K*` under 32 for the last case, cells of 9 to 11 bits, half of
each variance above the bound for smoothing, and deviations within the ratio 6.21. -/
structure Sized (r : Row) (b : ℕ) : Prop where
  corrupt : 1 ≤ r.f ∧ r.T = 2 * r.f + 1 ∧ r.T ≤ r.N ∧ r.T ≤ 17
  active : r.f + 1 ≤ r.active ∧ r.active ≤ r.T
  deviation : 240 ≤ r.B4 ∧ r.B4 ≤ 1020
  chain : 1 ≤ r.nE ∧ r.nE ≤ 21 ∧ 256 * r.nE ≤ r.far ∧ r.far / 256 < 32
  bits : 9 ≤ b ∧ b ≤ 11
  smooth : 2 * (32 * 941 ^ 2) ≤ (variances r b).1 ∧ 2 * 941 ^ 2 ≤ (variances r b).2
  ratio : 100 ^ 2 * (variances r b).1 ≤ 621 ^ 2 * (variances r b).2

/-- **The derived numbers of each row are the values of their formulas, and the row lies in the ranges.** -/
def RowValues : Prop := rows.length = 28 ∧ ∀ x ∈ rows, Derived x.1 ∧ Sized x.1 x.2

/-- **Lemma 9 (c) of `proofs/pingo.md` on each row**, and the room of 7.3 nats on both sides of the last case. -/
def RowWindow : Prop := ∀ x ∈ rows, x.1.Window ∧
  7.3 ≤ ((x.1.far : ℝ) - (x.1.v1 - 1)) * delta ∧ 7.3 ≤ ((x.1.v0 : ℝ) + 2 ^ 13 - (x.1.far + 255)) * delta

/-- **`2⁷² (Z - 1)` with the cut is at most 0.28** on each row. The term `2⁻¹¹⁸` pays for the exception of the lemma on rotations, and `T' 2⁻⁸⁶` is the cut.
The mean is finite, so `Z` is no default value. -/
def RowLack : Prop := ∀ x ∈ rows, Scores.worst x.1 Scores.lackMean ≠ ⊤ ∧
  2 ^ 72 * (Scores.rowZ x.1 + 2⁻¹ ^ 118 - 1 + x.1.active / 2 ^ 86) ≤ 0.28

/-- **A total beyond 7.3 nats**, for exact rotations. -/
def RowTail : Prop := ∀ x ∈ rows, Scores.worst x.1 Scores.tailMean ≠ ⊤ ∧ Scores.rowTail x.1 ≤ 2⁻¹ ^ 202 ∧
  (x.1.B4 ≠ 1011 → Scores.rowTail x.1 ≤ 2⁻¹ ^ 215)

end Ml87.Pingo
