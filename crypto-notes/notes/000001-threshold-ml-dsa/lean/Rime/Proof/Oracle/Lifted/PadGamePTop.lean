import Rime.Proof.Oracle.Lifted.PadGamePComp
import Rime.Proof.Oracle.Lifted.PadGamePLate
import Rime.Proof.Oracle.Lifted.PadGamePLateHid
import Rime.Proof.Oracle.Lifted.PadGamePRep
namespace Common.PadGame
theorem carry : Carry := fun St Sd Y _ _ _ ν m D =>
  ⟨_, _, host ν m, out ν m, host_ok ν m, secret St Sd Y ν m,
    (repeats St Sd Y ν m D).trans (add_le_add (composed St Sd Y ν m D) le_rfl), later St Sd Y ν m D⟩
end Common.PadGame
