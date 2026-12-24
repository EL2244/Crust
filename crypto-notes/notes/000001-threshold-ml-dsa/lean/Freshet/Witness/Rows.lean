import Freshet.Statement.Core
import ShortLived.Draw
/-! # The core at the rows of Freshet

A row fixes the sampler's weights for the two parts of a key lot and of a nonce lot, the bits `b` of a nonce lot's body,
the budget `B` that the proof uses and the number `L` of views of a key, which is the core's `cap`. The design's rows
depend on `f`: `L = 1024` up to `f = 12`, 512 up to `f = 21` and 256 above, and `b = 13` up to `f = 8` and 14 above.

The core takes `w₁` from the adversary, and its reductions open the slots of `ShortLived` at a fixed offset, so the radius
of steering of the signer below serves only the mass term of `ShortLived`' bound; it is 0 here.

* `RowsFit`: each row's signer meets the premises of `ShortLived.Bound`, the key keeps widths of at least 26 and 7.5 once
  the budget is spent, and both factors of the bound are at most 1.004.
* `RowsBudget`: at each row the chance that the `L` challenges of a key exceed the budget is at most `2^-160`.
* `RowsImageNear`: at each row the public form of a nonce's image, at any rotation, is at most `1 + imageE` times as
  likely as the form of a uniform vector, for all matrices but a share `2^-200` (`Common.Smoothing` at the widths 7,970 and
  1,240, which each row's nonce exceeds). `imageE` is about `2^-77`. -/
noncomputable section
namespace Freshet.Rows
open Common ShortLived

/-- A row: the number of views of a key, the weights of the key lot's two parts and of the nonce lot's two parts, the bits
of a body and the budget. -/
structure Row where (L : ℕ) (s1 s2 y1 y2 : List ℕ) (b B : ℕ)
/-- The rows of the design, for `f ≤ 8`, `f ≤ 12`, `f ≤ 21` and larger `f`. -/
def rows : List Row := [
  ⟨1024, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 160], 13, 78713⟩,
  ⟨1024, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 160], 14, 78713⟩,
  ⟨512, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 119], 14, 46529⟩,
  ⟨256, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 89], 14, 29002⟩]
/-- The signer of a row: Nilas's sampler for the key lot and the nonce lots, bodies of `b` bits, `cap = L`. -/
def Row.signer (w : Row) : Signer := rounded (Draw.pair w.s1 w.s2) (Draw.pair w.y1 w.y2) w.B w.L w.b 0
/-- The deviations of the exact Gaussians that the row's distributions approach. -/
def Row.widths (w : Row) : Widths := ⟨Draw.spread w.s1, Draw.spread w.s2, Draw.spread w.y1, Draw.spread w.y2⟩

/-- **The rows meet the premises of the one-signer bound**, with a sampler's excess of `2^-77` and a mass of
`16/2^1000`; the key keeps widths of at least 26 and 7.5 after the budget, and both factors are at most 1.004. -/
def RowsFit : Prop := ∀ w ∈ rows,
  w.signer.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧
  26 ≤ Widths.post w.B w.widths.s1 w.widths.y1 ∧ 7.5 ≤ Widths.post w.B w.widths.s2 w.widths.y2 ∧
  keyFactor w.signer w.widths (1 / 2 ^ 77) ≤ 1.004 ∧ endFactor w.signer w.widths (1 / 2 ^ 77) ≤ 1.004

/-- **The budget holds at the rows.** The `L` challenges of a key, from uniform answers of `H`, exceed the budget at
some root with chance at most `2^-160`. -/
def RowsBudget : Prop := ∀ w ∈ rows, Core.overBudget w.signer ≤ 1 / 2 ^ 160

/-- The excess of the ratio: the sampler's `2^-77` and the smoothing error `2^-240`. -/
def imageE : ℝ := (1 + 1 / 2 ^ 77) * ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)) - 1

/-- **The image of a nonce is nearly uniform at the rows.** -/
def RowsImageNear : Prop := ∀ w ∈ rows, Core.ImageNear w.signer imageE (1 / 2 ^ 200)
end Freshet.Rows
