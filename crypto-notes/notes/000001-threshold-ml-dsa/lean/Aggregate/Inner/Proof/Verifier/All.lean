import Aggregate.Inner.Proof.BoolHalf.All
import Aggregate.Inner.Proof.BoolHalf.Pins
import Aggregate.Inner.Proof.Link.All
import Aggregate.Inner.Proof.Machine.Top
import Aggregate.Inner.Proof.Opening.Main
import Aggregate.Inner.Proof.RingCheckBase.All
import Aggregate.Inner.Proof.Verifier.Top

namespace Aggregate.Iop.Inner

theorem base_sound : BaseStmt :=
  base_of Open.open_sound XLink.xlink_sound machine_sound front_all.1 front_all.2.1 front_all.2.2.1
    bool_all.1 bool_all.2.2.2 fun S => BoolProof.pinned_ok S.M.s S.msg

end Aggregate.Iop.Inner
