import Aggregate.Unregistered.Proof.Inner.Bool
import Aggregate.Unregistered.Proof.Inner.BoolTie
import Aggregate.Unregistered.Proof.Inner.FrontAll
import Aggregate.Unregistered.Proof.Inner.LinkAll
import Aggregate.Unregistered.Proof.Inner.Machine
import Aggregate.Unregistered.Proof.Inner.Step
import Aggregate.Unregistered.Proof.Inner.Top

namespace Aggregate.Iop.Inner.Any

theorem slot_tie : SlotTieStmt := fun _ _ _ β n lr0 s a h j hj hs => BoolK.circuit_full β n lr0 s a h j hs hj

theorem consts (S : Digested) : Consts S.bool8 Fields.β := pinned_consts _ _ _

theorem base_sound : BaseStmt :=
  base_of XLink.xlink_sound machine_sound front_all.1 front_all.2.1 front_all.2.2.1 bool_sound step_checks slot_tie consts

theorem base_ext : BaseExtStmt := base_ext_of slot_tie

theorem base_live : BaseLiveStmt :=
  base_live_of XLink.xlink_live machine_live front_all.2.2.2.2 front_all.2.2.1 bool_live consts

end Aggregate.Iop.Inner.Any
