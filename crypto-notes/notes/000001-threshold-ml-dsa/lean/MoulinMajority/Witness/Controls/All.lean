import MoulinMajority.Witness.Controls.Fit
import MoulinMajority.Witness.Controls.Lock
import MoulinMajority.Witness.Controls.Pad
import MoulinMajority.Witness.Controls.Rows
import MoulinMajority.Witness.Controls.Wave
import MoulinMajority.Witness.Controls.Weight
namespace MoulinMajority.Ablation
theorem controls : Controls := ⟨tooMany, noFit, showAfterLock, noLock, fromZero, oneTry, noRows, noPads, ownRid⟩
end MoulinMajority.Ablation
