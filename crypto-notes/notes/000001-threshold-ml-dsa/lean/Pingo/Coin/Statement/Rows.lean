import Mathlib

/-! # Pingo: the unit of scores, and the rows of parameters

Scores are integers in the unit `δ = ln 2 / 256`. A *row* fixes the sizes of a signer set, the deviations of the nonces,
the deviation `B` of one score, the level `Λ` and the length `n_E` of the chain of the coin. Seven further numbers are
derived from these. The list `rows` holds the sixteen rows of Table 5 of proofs/pingo.md in its order, with the derived numbers written out,
so that a claim on all rows can be checked by computing. The claim `RowValues` says that each written number is the exact
value of its formula, and `RowSizes` lists ranges that the lemmas of that file read.

The deviations, `B`, `Λ` and `n_E` are inputs. That file chooses them by a program, so that most keys pass the key check and the
mean mass of the lack is about `2⁻⁷⁴` for each attempt. No claim of this folder states that rule or that figure, so `Values`
and `Sizes` do not tell a safe row from an unsafe one. The specification prints `B̃`, `v₀`, `v₁`, `far` and `extra` for the ten rows on
a ramp key. The other derived numbers here come from its formulas. -/
noncomputable section
namespace Pingo.Coin

/-- `δ`, the unit of scores, in nats. -/
def delta : ℝ := Real.log 2 / 256

/-- `ϖ`, the scale of the coefficients of `κ`. -/
def varpi : ℝ := 2 ^ 14 / delta

/-- The four ways to make a key: on a ramp, from stock pieces, from stock pieces on a small family of sets, and from stock
coefficients on a covering. -/
inductive Key
  | ramp | stock | family | covering
  deriving DecidableEq

/-- A row of parameters. -/
structure Row where
  key : Key
  /-- The size of a signer set. -/
  T : ℕ
  /-- The number of parties. -/
  N : ℕ
  /-- The bound on corrupt parties. -/
  f : ℕ
  /-- `T'`, the number of active signers in a block. -/
  active : ℕ
  /-- The deviation of the first part of the nonces, as a total over the active signers. -/
  dev1 : ℕ
  /-- The deviation of the second part, with the rounding of the cells. -/
  dev2 : ℕ
  /-- `10⁴ B`. -/
  B4 : ℕ
  /-- `100 Λ`. -/
  level2 : ℕ
  /-- `n_E`, the number of fair bits in the chain of the coin. -/
  nE : ℕ
  /-- `B̃`, the deviation of a score at the scale `ϖ`. -/
  Bt : ℕ
  /-- The first value of the window. -/
  v0 : ℕ
  /-- The first value after the window. -/
  v1 : ℕ
  /-- The value that stands for `256 K` when all bits of the chain are ones. -/
  far : ℕ
  /-- The constant term of the equation for the gap. -/
  half : ℕ
  /-- `Θ`, the bound on the gap. -/
  theta : ℕ
  /-- A masked entry of size `m` travels in `m + extra` bits. -/
  extra : ℕ
  deriving DecidableEq

namespace Row
variable (r : Row)

/-- `B`, the deviation of one score, in nats, as the table prints it. -/
def B : ℝ := r.B4 / 10 ^ 4

/-- `Λ`, the level, in nats. -/
def level : ℝ := r.level2 / 100

/-- `n₀`, the number of sets of `f` signers without a given signer. -/
def sets : ℕ := (r.T - 1).choose r.f

/-- `V₁`, the variance of the first part of one signer's nonce before its rounding. -/
def V1 : ℕ := r.dev1 ^ 2 / r.active

/-- `V₂`, the same for the second part. The term `⌈2²⁶/12⌉ = 5592406` stands for the rounding of the cells. -/
def V2 : ℕ := r.dev2 ^ 2 / r.active - 5592406

/-- The derived numbers are the exact values of their formulas. The number `far` is given in both forms: by integer division,
and as the multiple of 256 nearest to `2¹² - 128 + (v₀ + v₁)/2`, with no tie. The constant `half` is
`⌊2⁶² B̃²/(ϖ² δ)⌉ = ⌊2²⁶ B̃² ln 2⌉`, and `Θ` is `2⁶³/δ` times the tolerance `δ + 0.0226 B̃/ϖ + 10⁻⁵`, rounded down. The number
`extra` is 44 plus the least `e` with `10⁴ 4^e > 2574² n₀`. For each size `m`, with the step `W = 2^(m+43)`, the length
`m + extra` is the least `b` with `2^(b-1) ≥ 9 · 2.86 W √n₀ + 2^(m+4)`. -/
structure Values : Prop where
  Bt : (r.Bt : ℤ) = ⌊varpi * r.B⌋
  v0 : (r.v0 : ℤ) = ⌈r.level / delta⌉
  v1 : (r.v1 : ℤ) = ⌈(r.level + 6) / delta⌉
  far : r.far = 256 * ((r.v0 + r.v1 + 8192) / 512)
  nearest : 256 ∣ r.far ∧ |(r.far : ℝ) - (2 ^ 12 - 128 + (r.v0 + r.v1) / 2)| < 128
  half : (r.half : ℤ) = round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  theta : (r.theta : ℤ) = ⌊2 ^ 63 / delta * (delta + 0.0226 * (r.Bt / varpi) + 1 / 10 ^ 5)⌋
  extra : 44 ≤ r.extra ∧ IsLeast {e | 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ e} (r.extra - 44)
  length : ∀ m : ℕ, IsLeast {b : ℕ | 9 * 2.86 * (2 : ℝ) ^ (m + 43) * √r.sets + 2 ^ (m + 4) ≤ 2 ^ b / 2} (m + r.extra)

/-- Ranges that the lemmas read. The sizes of sets are those of the setting, where keys from stock pieces have `T' = f + 1`.
Lemma 2 asks for `T ≤ 17` and `B ≤ 0.17`, the tail of scores beyond `30 B` in Lemma 11 is computed for `B > 0.04`, the engine asks
for `n_E ≤ 21` and `far/256 < 32`, and the smoothing of the nonces for `Σ/2 ⪰ diag(32 · 1183², 1183²)`. The programs for the key check and
the nonce ask for `ω² = max(1200²/V₂, 32 · 1183²/V₁) < 1` and `6.45 √(V₁/V₂) < 40.1`. -/
structure Sizes : Prop where
  corrupt : 1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.T ∧ r.T ≤ r.N ∧ r.T ≤ 17
  active : r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ r.T - r.f ≤ r.N - r.active + 1
  deviation : 400 < r.B4 ∧ r.B4 ≤ 1700
  chain : 1 ≤ r.nE ∧ r.nE ≤ 21
  window : r.v0 < r.v1 ∧ r.v1 < 2 ^ 12
  far : 256 * r.nE ≤ r.far ∧ r.far + 256 ≤ 2 ^ 13
  stock : r.key = .stock ∨ r.key = .family → r.active = r.f + 1
  nonce : 2 * (32 * 1183 ^ 2) ≤ r.V1 ∧ 2 * 1183 ^ 2 ≤ r.V2
  widths : 1200 ^ 2 < r.V2 ∧ 645 ^ 2 * r.V1 < 4010 ^ 2 * r.V2
end Row

/-- The sixteen rows. The columns are those of `Row`, in order. -/
def rows : List Row := [
  ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376, 7374370726287385786, 14323120023788740558, 50⟩,
  ⟨.ramp, 5, 7, 2, 3, 115000, 20250, 696, 114, 12, 421156, 422, 2638, 5376, 8250710194134210690, 14615665073563454606, 50⟩,
  ⟨.ramp, 5, 7, 2, 5, 115000, 20250, 427, 90, 12, 258382, 333, 2549, 5376, 3105488028661950010, 12544745358332120153, 50⟩,
  ⟨.ramp, 5, 9, 2, 3, 115000, 20250, 716, 117, 12, 433258, 433, 2649, 5632, 8731694441144026151, 14769634813163941229, 50⟩,
  ⟨.ramp, 7, 10, 3, 4, 117500, 20750, 845, 160, 14, 511318, 591, 2807, 5632, 12161510283153236263, 15762766351191869321, 51⟩,
  ⟨.ramp, 7, 10, 3, 7, 115000, 20250, 460, 115, 12, 278350, 425, 2641, 5376, 3604025039097932728, 12798791611872238885, 51⟩,
  ⟨.ramp, 9, 13, 4, 7, 117500, 20750, 616, 154, 13, 372747, 569, 2785, 5632, 6462992647779727454, 13999773392492560793, 52⟩,
  ⟨.ramp, 9, 13, 4, 9, 117500, 20500, 475, 135, 13, 287427, 499, 2715, 5632, 3842912289793779185, 12914275277907077513, 52⟩,
  ⟨.ramp, 13, 19, 6, 13, 117500, 21250, 495, 169, 14, 299529, 625, 2841, 5632, 4173333595727311692, 13068245017507564135, 54⟩,
  ⟨.ramp, 17, 25, 8, 17, 117500, 21750, 516, 202, 15, 312236, 747, 2963, 5888, 4534937411740177557, 13229911971821180357, 56⟩,
  ⟨.stock, 5, 5, 2, 3, 107500, 21750, 1060, 173, 14, 641416, 639, 2855, 5632, 19137487786913449174, 17417960135900521499, 50⟩,
  ⟨.family, 5, 5, 2, 3, 100000, 21250, 822, 134, 13, 497400, 495, 2711, 5632, 11508451986699869231, 15585692244783046580, 50⟩,
  ⟨.family, 5, 7, 2, 3, 110000, 21500, 932, 152, 13, 563962, 562, 2778, 5632, 14794661477695792825, 16432538535254670327, 50⟩,
  ⟨.family, 5, 9, 2, 3, 110000, 21750, 1127, 184, 14, 681959, 680, 2896, 5632, 21633255463749630618, 17933775303031783204, 50⟩,
  ⟨.covering, 7, 10, 3, 7, 107500, 22250, 850, 212, 15, 514343, 783, 2999, 5888, 12305832958001409320, 15801252424757517316, 51⟩,
  ⟨.covering, 9, 13, 4, 9, 112500, 23250, 1015, 286, 17, 614186, 1057, 3273, 6144, 17547092835400645384, 17071521860464952937, 52⟩]

/-- **The derived numbers of each row are the values of their formulas.** -/
def RowValues : Prop := ∀ r ∈ rows, r.Values

/-- **Each row lies in these ranges.** -/
def RowSizes : Prop := rows.length = 16 ∧ ∀ r ∈ rows, r.Sizes

end Pingo.Coin
