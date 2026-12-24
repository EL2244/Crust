import MoulinMajority.Witness.Controls.RunShowBadRare
import MoulinMajority.Witness.Controls.RunShowBlindTop
import MoulinMajority.Witness.Controls.RunShowLockPays
import MoulinMajority.Witness.Controls.RunShowSplit
noncomputable section
namespace MoulinMajority.Ablation.Game

theorem splits_show : Splits own false := ⟨dithsLaw3, splitsFirst own false⟩
theorem splits_lock : Splits (memberC false true true) true := ⟨dithsLaw3, splitsFirst (memberC false true true) true⟩
theorem copyPays_show : CopyPays own false := copyPays_show_done
theorem copyPays_lock : CopyPays (memberC false true true) true := copyPays_lock_done
theorem redrawnPays_show : RedrawnPays own false := redrawnPays_show''
theorem redrawnPays_lock : RedrawnPays (memberC false true true) true := redrawnPays_lock''
theorem badRare : BadRare := badRare'

theorem showHub_show2 : ShowHub own false :=
  showHub_of2 (walks2_of splits_show copyPays_show redrawnPays_show badRare)
theorem showHub_lock2 : ShowHub (memberC false true true) true :=
  showHub_of2 (walks2_of splits_lock copyPays_lock redrawnPays_lock badRare)
end MoulinMajority.Ablation.Game
