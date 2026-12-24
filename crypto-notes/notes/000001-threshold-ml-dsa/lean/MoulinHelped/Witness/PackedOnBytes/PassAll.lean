import MoulinHelped.Witness.PackedOnBytes.PassDutyAll
import MoulinHelped.Witness.PackedOnBytes.PassKeyAll
import MoulinHelped.Witness.PackedOnBytes.PassMachTop
import MoulinHelped.Witness.PackedOnBytes.PassOnAll
import MoulinHelped.Witness.PackedOnBytes.PassStart
import MoulinHelped.Witness.PackedOnBytes.PassValAll
namespace MoulinHelped.ByteMove.PkWit.Pass
theorem passes_of_values (V : PackValues) : Passes :=
  passes_of Mach.machine2 R5.PassKey.keyOn2
    (packOn_of V Start.pkStarts Duty.pkBegin Duty.pkEarly Duty.pkLock Duty.pkStop)
theorem passes : Passes := passes_of_values Val.packValues
end MoulinHelped.ByteMove.PkWit.Pass
