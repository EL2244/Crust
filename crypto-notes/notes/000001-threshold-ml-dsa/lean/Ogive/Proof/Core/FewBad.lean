import Ogive.Proof.Plan.Forms
import AllLive.Proof.Facts.Rate
import AllLive.Proof.Facts.Table
import Rime.Proof.Figures.Smooth
import Rime.Proof.Figures.Even
/-! # Few matrices and tables are bad -/
noncomputable section
namespace Ogive
open Classical Common
set_option exponentiation.threshold 900

theorem fewBad : FewBad := by
  refine ⟨?_, ?_, ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (Rime.Constants.fewBad.trans_eq (congrArg _ ?_))
    unfold Rime.Constants.deltaA; rw [zpow_neg, one_div]; norm_num
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((AllLive.Proof.fewUneven AllLive.Proof.filterRate).trans_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (Rime.Constants.fewUneven.trans_eq (congrArg _ ?_))
    unfold Rime.Constants.deltaE; rw [zpow_neg, one_div]; norm_num
end Ogive
