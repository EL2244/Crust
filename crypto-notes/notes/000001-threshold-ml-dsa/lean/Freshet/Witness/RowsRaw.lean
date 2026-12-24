import Freshet.Witness.Rows
import Freshet.Statement.Late
/-! # The premise on the image of a nonce, at the rows

At each row the image of an exact Gaussian nonce is at most `1 + rawE` times as likely as a uniform vector, for all matrices
but a share `2^-200` (`Common.Smoothing` at the widths 7,970 and 1,240, which each row's nonce exceeds). With `RowsFit`
this meets the premises of `Core.Late.Bound`. `RowsBudget` bounds its term `overBudget`, and `RowsLate` gives the bound in
figures. -/
noncomputable section
namespace Freshet.Rows
open Common ShortLived

/-- The excess of the ratio, from the smoothing error `2^-240`. It is about `2^-239`. -/
def rawE : ℝ := (1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240) - 1

/-- **The image of an exact nonce is nearly uniform at the rows**, with an excess between 0 and `2^-238`. -/
def RowsRawNear : Prop := (∀ w ∈ rows, Core.Late.RawNear w.widths rawE (1 / 2 ^ 200)) ∧ 0 ≤ rawE ∧ rawE < 1 / 2 ^ 238

/-- **The core's bound in figures.** At each row, a forger with at most `2^129` calls of `H` that no answer allowed wins with
chance at most `1.004 eM + 1.005 (L + 1) eS + 1.001 · 2^-160`, where `eM ≥ 0` bounds the advantage of `toKey` against MLWE and `eS`
that of each `toSis` against SelfTargetMSIS. -/
def RowsLate : Prop := ∀ w ∈ rows, ∀ (𝒜 : Core.Adversary w.signer) (q : ℕ) (eM eS : ℝ), q ≤ 2 ^ 129 →
  (∀ a, (𝒜 a).Calls Core.Move.isHash q) → 0 ≤ eM → World.rom.mlwe65 (Core.Late.toKey w.widths 𝒜) ≤ eM →
  (∀ g, World.rom.stmsis65 (Core.Late.toSis w.widths g 𝒜) ≤ eS) →
  Core.chance w.signer Core.consentAnswer 𝒜 ≤ 1.004 * eM + 1.005 * (w.L + 1) * eS + 1.001 / 2 ^ 160
end Freshet.Rows
