import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Bridge
import Common.Laws
import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Rime.Model.Functions
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.Defs
import Rime.Proof.Lemmas.Renyi.Resp
import Rime.Proof.Lemmas.CommitReveal.GESib
import Rime.Proof.Lemmas.CommitReveal.EPt
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintDefs2
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodCert
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodNum
import Rime.Proof.Lemmas.Hybrids.GPCond
import Rime.Proof.Lemmas.Gadget.Open
import Rime.Proof.Lemmas.Hybrids.GPFold
import Ml87.Glaze.Rime.Proof.Lemmas.Binding.SmInst
import Rime.Proof.Lemmas.Hints.Round
-- A copy of `Rime.Mldsa87.Proof.Figures.Smooth`, cut to what is used here, with no constant changed.
open Common Rime.Lemmas Rime.Lemmas.Binding Rime.Lemmas.GaussianHints Rime.Lemmas.Hints
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply prodPMF)
open Rime.Lemmas.Renyi.Resp (e1)
theorem chance_eq_prA (E : Mat → Prop) : chance (unif Mat) E = prA 8 7 E := by
  rw [chance, PMF.toOuterMeasure_apply, prA, Ex]
  refine tsum_congr fun A => ?_
  by_cases g : E A
  · rw [Set.indicator_of_mem (by simpa using g), ind]
    exact ((congrArg _ (if_pos g)).trans (mul_one _)).symm
  · rw [Set.indicator_of_notMem (by simpa using g), ind]
    exact ((congrArg _ (if_neg g)).trans (mul_zero _)).symm
theorem ofReal_two_zpow (n : ℕ) : ENNReal.ofReal (2 ^ (-(n : ℤ))) = 2⁻¹ ^ n := by
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow, zpow_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem few_bad : chance (unif Mat) (¬ Good ·) ≤ .ofReal (2 ^ (-290 : ℤ)) := by
  rw [chance_eq_prA]; exact Good.goodNum_holds.1.trans_eq (ofReal_two_zpow 290).symm

end Rime.Mldsa87.Constants
