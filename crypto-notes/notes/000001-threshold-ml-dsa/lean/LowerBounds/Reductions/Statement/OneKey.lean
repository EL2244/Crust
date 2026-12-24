import LowerBounds.Reductions.Statement.Shown
import Common.MLDSA
/-! # A stock key has one short preimage

The adversary of the lower bounds searches for a secret key with the public image. A reduction that drew the key itself can
play it with its own key, since almost no matrix gives two keys of the standard's range the same image. The fact covers
stock keys only. At the widest keys that `ShortKeys` admits, two keys can share an image. -/
noncomputable section
namespace LowerBounds.Reductions
open Common
open scoped ENNReal

/-- For a uniform matrix, two different pairs with coefficients in `[-4, 4]` have the same image `A s₁ + s₂` with probability
at most `2^(-9000)`. -/
def OneShortKey : Prop :=
  chance (unif Mat) (fun A => ∃ s s' : Pair, s ≠ s' ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ size s'.1 ≤ 4 ∧ size s'.2 ≤ 4 ∧
    image A s = image A s') ≤ 1 / 2 ^ 9000

end LowerBounds.Reductions
