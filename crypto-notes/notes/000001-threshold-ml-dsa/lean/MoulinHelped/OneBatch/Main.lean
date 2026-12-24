import MoulinHelped.OneBatch.Proof.Sound
import MoulinHelped.OneBatch.Proof.Blames
/-! # The finding of one batch: the theorems -/
namespace MoulinHelped.OneBatch.Main
theorem same_run : SameRun := sameRun
theorem finding_sound : Sound := sound
theorem finding_fair : Fair := fair
theorem blames : Blames := OneBatch.blames
end MoulinHelped.OneBatch.Main
