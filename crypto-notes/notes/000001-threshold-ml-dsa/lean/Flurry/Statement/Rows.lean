import Flurry.Statement.Ideal
import ShortLived.Draw
/-! # The parameter rows of the specification

A row serves keys of up to `most` makers. It fixes the sampler's weights for the two parts of a nonce, the bits `b` of a
nonce's commitment, two budgets and the radius of steering. A piece has the weights `(1, 7)` and `(1, 3)` in all rows, and the
peak of a challenge's load, above which Answer refuses, is 640. The larger budget leaves a piece a second width just above 6, the smaller one just above 7.5:
the margins are thin by design, as `RowsTight` shows. -/
noncomputable section
open Common
namespace Flurry.Rows
open Finset ShortLived

structure Entry where (most : ℕ) (y1 y2 : List ℕ) (b large small : ℕ) (R : ℤ)
def table : List Entry := [
  ⟨3, [1, 7, 49, 346, 2446], [1, 7, 49, 346, 449], 11, 1441100, 910600, 50205⟩,
  ⟨5, [1, 7, 49, 346, 2446], [1, 7, 49, 346, 262], 11, 849300, 536600, 50212⟩,
  ⟨10, [1, 7, 49, 346, 2446], [1, 7, 49, 297], 11, 403500, 255000, 50189⟩,
  ⟨16, [1, 7, 49, 346, 2119], [1, 7, 49, 239], 12, 265100, 167500, 50174⟩,
  ⟨25, [1, 7, 49, 346, 1682], [1, 7, 49, 186], 12, 164900, 104200, 50142⟩,
  ⟨40, [1, 7, 49, 346, 1312], [1, 7, 49, 141], 12, 99400, 62800, 50202⟩,
  ⟨64, [1, 7, 49, 346, 1014], [1, 7, 49, 110], 13, 64700, 40900, 50190⟩,
  ⟨100, [1, 7, 49, 346, 783], [1, 7, 49, 80], 13, 39300, 24800, 50102⟩,
  ⟨128, [1, 7, 49, 346, 672], [1, 7, 49, 65], 13, 29700, 18700, 50083⟩]
/-- The first row that serves `D` makers. Past the table the last row stands in, which keeps the premises of the bound and makes
no claim that sessions succeed there. -/
def entry (D : ℕ) : Entry := (table.find? fun e => D ≤ e.most).getD (table.getLast (by decide))
def row (large : Bool) (D : ℕ) : Row :=
  let e := entry D
  ⟨e.b, if large then e.large else e.small, e.R, Draw.spread e.y1, Draw.spread e.y2, Draw.pair e.y1 e.y2⟩
/-- A group on these rows. -/
def setting (large : Bool) (N T U : ℕ) (C : Finset (Fin N)) : Setting :=
  ⟨N, T, U, 640, C, Draw.spread [1, 7], Draw.spread [1, 3], Draw.pair [1, 7] [1, 3], row large⟩
/-- **The rows meet the premises.** Every group with fewer than `T` corrupt parties meets them with a sampler's excess of
`2^-77`, and its nonces are wide. The factor for splitting off a stock secret is at most 1.62 at the larger budget and 1.004 at the smaller one, and for
up to `2^64` Reveals the factor for rounding is at most `1 + 2^-34`. -/
def RowsFit : Prop :=
  (∀ large N T U (C : Finset (Fin N)), #C < T → T ≤ N → N < q →
    (setting large N T U C).Fit (1 / 2 ^ 77) ∧ (setting large N T U C).Keeps 25 (if large then 6 else 7.5) ∧
      (setting large N T U C).Wide) ∧
  splitting 25 6 ≤ 1.62 ∧ splitting 25 7.5 ≤ 1.004 ∧ ∀ v ≤ 2 ^ 64, rounding v ≤ 1 + 1 / 2 ^ 34
/-- The budgets are near the largest that keep these widths: in each row the test of `Setting.Keeps` fails at a second width
that is 0.02 higher. -/
def RowsTight : Prop := ∀ large D, 1 / (if large then 6.02 else 7.52) ^ 2 - 1 / Draw.spread [1, 3] ^ 2 ≤
  (row large D).B / ((row large D).σ2 ^ 2 - 4)
end Flurry.Rows
