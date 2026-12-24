import Aggregate.Inner.Proof.BoolHalf.Aff
import Aggregate.Inner.Proof.BoolHalf.Carried
import Aggregate.Inner.Proof.BoolHalf.Inner
import Aggregate.Inner.Proof.BoolHalf.Lin
import Aggregate.Inner.Proof.BoolHalf.Main

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Inner.BoolProof

theorem bool_sound : BoolStmt := bool_sound_of bool_row bool_inner bool_lin bool_aff bool_carried

theorem bool_live : BoolLiveStmt := bool_live_of bool_row bool_inner bool_lin bool_aff bool_carried

end Aggregate.Iop.Inner
