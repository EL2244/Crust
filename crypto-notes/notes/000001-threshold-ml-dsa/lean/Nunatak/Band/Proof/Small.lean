import Nunatak.Band.Proof.SignerOpen
import Nunatak.Band.Proof.SignerRates
import Nunatak.Band.Proof.SignerStop
import Nunatak.Band.Proof.Dealer.Top
import Common.Regularity.Main
/-! # The loss of one attempt is small

The loss is at most the signer's distance plus the dealer's distance plus `7/4` of the term of the fine view, each of which
has a small mean over the matrix. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity
open scoped BigOperators

theorem statDist_nonneg' {β : Type} (p p' : PMF β) : 0 ≤ statDist p p' :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem signerGap_nonneg (A : Mat) : 0 ≤ signerGap A := Real.iSup_nonneg fun _ => statDist_nonneg' _ _
theorem dealerGap_nonneg (A : Mat) : 0 ≤ dealerGap A := Real.iSup_nonneg fun _ => statDist_nonneg' _ _

set_option exponentiation.threshold 512 in
/-- **The loss is small**, from the signer's and the dealer's views and the fine view. -/
theorem small_of (h1 : SmallSigner) (h2 : SmallDealer) : Small := by
  have hf := Common.Regularity.Main.meanFine
  have hle : ∀ A, min 1 (lossOf A) ≤ signerGap A + dealerGap A + 7 / 4 * fine A := fun A => by
    refine (min_le_right _ _).trans ?_
    unfold lossOf
    have := max_le_add_of_nonneg (signerGap_nonneg A) (dealerGap_nonneg A)
    linarith
  refine (expect_le_expect fun A _ => hle A).trans ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
  have a := h1
  have b := h2
  have c := hf.2
  unfold SmallSigner at a
  unfold SmallDealer at b
  have : (1 : ℝ) / 2 ^ 200 + 1 / 2 ^ 300 + 7 / 4 * (1 / 2 ^ 395) ≤ 1 / 2 ^ 199 := by norm_num
  nlinarith


/-- **A signer's view**: over a uniform matrix the mean distance is at most `2^-200`. -/
theorem smallSigner : SmallSigner := smallSigner_of openRates stopBound'

/-- **The loss is small**: over a uniform matrix the mean of the loss of one attempt is at most `2^-199`. -/
theorem small : Small := small_of smallSigner smallDealer

end Nunatak.Band
