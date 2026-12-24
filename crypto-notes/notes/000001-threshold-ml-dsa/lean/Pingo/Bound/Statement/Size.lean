import Pingo.Bound.Statement.Figures
import Pingo.Scores.Statement.Cheaters

/-! # Pingo: the size of `Z`, of the tail at 7.3 nats and of the far terms of the lack

The file proofs/pingo.md takes two numbers of each row from a program: the mean mass of the lack, which gives `Z`, and the chance that the
honest scores and the extreme scores of the cheaters sum to more than 7.3 nats in size. `Scores.rowZ` and `Scores.rowTail`
define both from exact distributions: the rounded normal score of an honest signer, and the shell and the cosine of a
cheater under a Haar rotation. `RowLack` and `RowTail` bound them from above with no premise. The means are finite, so the numbers
are not default values, and no lower bound is claimed.

These numbers bound no forger by themselves. They reach the game only for exact draws and through the lemma on computed
rotations: `Scores.FromRotations` gives `Z + 2⁻¹¹⁸` and the tail plus `f 2^{-169.9}`, and `Statement/Sized` reads both. For the keys of
rows 12 to 14, on small families, no dealer is written, so the game on attempts has no content there.
So the chance that one attempt pays is led by `f 2^{-169.9}`, and not by `2⁻³⁵²`. No claim joins the tail to `Terms.stale` or `Terms.mid`. -/
noncomputable section
namespace Pingo.Bound
open Glaze.Terms (bits)
open Common (mean ind indep)
open Pingo.Coin (rows delta)
open Pingo.Scores (rowZ rowTail pi1 worst lackMean tailMean tops)
open Pingo.Relation (dev)

/-- **The last column of Table 5**, as an upper bound up to the rounding of its last digit. -/
def RowLack : Prop := ∀ x ∈ lines, 1 ≤ rowZ x.1 ∧ 2 ^ 72 * (rowZ x.1 + bits 118 - 1) ≤ (x.2.lack3 + 0.5) / 1000

/-- **The tail at 7.3 nats** for exact rotations is at most `2⁻³⁵²` on each row. -/
def RowTail : Prop := ∀ ρ ∈ rows, rowTail ρ ≤ bits 352

/-- **Both means are finite.** -/
def Finite : Prop := ∀ ρ ∈ rows, worst ρ lackMean ≠ ⊤ ∧ worst ρ tailMean ≠ ⊤

/-- **Each `Z` up to that of the row meets the figure on the lack** in `Terms.OnLine`, the premise of the claims on abstract games
at `α' = 26,900`. This restates `RowLack` and does not tie `Z` to a game. The claims on forgery read `Budget.OnLine` at `α' = 12,000`. -/
def OwnLack : Prop := ∀ x ∈ lines, ∀ t : Terms, t.OnRow x.1 → t.Z ≤ rowZ x.1 + bits 118 → t.α₁ = x.2.order → t.α' = 26900 →
  t.OnLine x

/-- **Scores far from their mean weigh little in the lack.** Take `h ≤ 17` honest scores, the largest total `m⁺` of `k ≤ 8` cheaters under
exact rotations, and any least total `m⁻`. Over the draws with some honest score beyond `30 B` from its mean, the lack has a mean
mass of at most `2⁻⁵⁷⁰`, with the factor for eight computed rotations. The mean does not cover the exception of chance `2^{-169.9}` in
`Scores.Rotations`. This checks one figure in the proof of Lemma 11. The heavy
draw is not modelled, no theorem reads this claim, and `KeyHops.far` stays a premise. -/
def FarTerms : Prop := ∀ ρ ∈ rows, ∀ h ≤ 17, ∀ k ≤ 8, ∀ bottom : ℤ → ℤ,
  ENNReal.ofReal (1 + bits 21.5) ^ 8 * mean (tops (Fin k) ρ) (fun top => mean (indep fun _ : Fin h => pi1 (dev ρ)) fun n =>
    ind (∃ i, 30 * dev ρ < |n i * delta + dev ρ ^ 2 / 2|) * ∑' v, ρ.lack (pure (∑ i, n i)) top (bottom top) v) ≤
    .ofReal (bits 570)

end Pingo.Bound
