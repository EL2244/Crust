import MoulinHelped.Witness.Fast.DuoPathReady
import MoulinHelped.Witness.Fast.KeyStart
import MoulinHelped.Witness.Fast.ReadyDuoC
noncomputable section
namespace MoulinHelped.Fast.Witness

theorem ready : Ready := ready_of start_of_keyed batch_readyC

theorem short_signs (bad : Bool) : ShortSigns bad := by
  cases bad
  · exact short_signs_of (duo_ready_false start_of_keyed batch_readyC)
  · exact short_signs_of (duo_ready_true start_of_keyed batch_readyC)
end MoulinHelped.Fast.Witness
