import Flurry.Proof.BoxComp
import Flurry.Proof.BoxRep
import Flurry.Proof.BoxLate
import Flurry.Proof.BoxLateHid
import Common.OracleGames.Statement.Hide
import Common.Prog
/-! # The proof of Carry -/
open Common
namespace Flurry.Box
theorem carry : Carry := fun St Sd Y _ _ _ ν m D =>
  ⟨_, _, host ν m, out ν m, host_ok ν m, secret St Sd Y ν m,
    (repeats St Sd Y ν m D).trans (add_le_add (composed St Sd Y ν m D) le_rfl), later St Sd Y ν m D⟩
end Flurry.Box
