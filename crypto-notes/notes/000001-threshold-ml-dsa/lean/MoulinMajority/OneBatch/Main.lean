import MoulinMajority.OneBatch.Proof.Sound
import MoulinMajority.OneBatch.Proof.Blames
/-! # The finding of one batch: the theorems -/
namespace MoulinMajority.OneBatch.Main
theorem same_run : SameRun := sameRun
theorem finding_sound : Sound := sound
theorem finding_fair : Fair := fair
theorem blames : Blames := OneBatch.blames
end MoulinMajority.OneBatch.Main
