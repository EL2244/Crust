import Aggregate.Inner.Proof.BoolHalf.Tie
import Aggregate.Inner.Proof.BoolHalf.Top

namespace Aggregate.Iop.Inner

theorem bool_all : BoolStmt ∧ BoolLiveStmt ∧ OneMessageStmt ∧ SlotTieStmt :=
  ⟨bool_sound, bool_live, one_message, slot_tie⟩

end Aggregate.Iop.Inner
