import Aggregate.Unregistered.Proof.Inner.MachineJoin
import Aggregate.Unregistered.Proof.Inner.MachineR2
import Aggregate.Unregistered.Proof.Inner.MachineR3
import Aggregate.Unregistered.Proof.Inner.MachineR45

namespace Aggregate.Iop.Inner.Any

theorem machine_sound : MachineStmt := fun K E _ _ _ _ _ _ P M xlink W κ hM hF hL hX =>
  ⟨machine_sound_of (r2_owes Trees.denseWith_sound Trees.dense_live K E) (r3_owes K E) (r45_owes K E)
    (r6_owes K E) P M xlink W κ hM hF hL hX, machine_draws P M xlink hF⟩

theorem machine_live : MachineLiveStmt :=
  fun K E _ _ _ _ _ _ P M xlink δ t a b hM hF hX h0 hδ hb hR =>
    machine_live_of (r2_owes Trees.denseWith_sound Trees.dense_live K E) (r3_owes K E) (r6_owes K E)
      (fun _ _ _ _ _ _ _ _ hM hW h0 h1 hin => r45_live hM hW h0 h1 hin)
      P M xlink δ t a b hM hF hX h0 hδ hb hR

end Aggregate.Iop.Inner.Any
