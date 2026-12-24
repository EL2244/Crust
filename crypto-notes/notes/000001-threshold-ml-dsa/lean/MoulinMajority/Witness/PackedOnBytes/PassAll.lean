import MoulinMajority.Witness.PackedOnBytes.PassDutyAll
import MoulinMajority.Witness.PackedOnBytes.PassKeyAll
import MoulinMajority.Witness.PackedOnBytes.PassMachTop
import MoulinMajority.Witness.PackedOnBytes.PassOnAll
import MoulinMajority.Witness.PackedOnBytes.PassStart
import MoulinMajority.Witness.PackedOnBytes.PassValAll
namespace MoulinMajority.ByteMove.PkWit.Pass
theorem passes_of_values (V : PackValues) : Passes :=
  passes_of Mach.machine2 R5.PassKey.keyOn2
    (packOn_of V Start.pkStarts Duty.pkBegin Duty.pkEarly Duty.pkLock Duty.pkStop)
theorem passes : Passes := passes_of_values Val.packValues
end MoulinMajority.ByteMove.PkWit.Pass
