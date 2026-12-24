import Aggregate.Inner.Proof.Machine.Join
import Aggregate.Inner.Proof.Machine.R2
import Aggregate.Inner.Proof.Machine.R3
import Aggregate.Inner.Proof.Machine.R45
import Aggregate.Inner.Proof.Machine.R6

namespace Aggregate.Iop.Inner

theorem machine_sound : MachineStmt := fun K E _ _ _ _ _ _ P M xlink W κ hM hF hL hX =>
  machine_sound_of (r2_owes Trees.denseWith_sound Trees.dense_live K E) (r3_owes K E) (r45_owes K E)
    (r6_owes K E) P M xlink W κ hM hF hL hX

end Aggregate.Iop.Inner
