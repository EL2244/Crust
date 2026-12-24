import Small.Bridge.A64Alu
import Small.Bridge.A64Bit
import Small.Bridge.A64Flow
import Small.Bridge.A64Mem
import Small.Bridge.A64Vec
/-! Each instruction that is read as an operation does it. -/
namespace Small.A64
open Bridge

/-- Takes h : (do ..) = some m apart. -/
local macro "parts" h:ident : tactic => `(tactic| (
  revert $h:ident
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, x_some, q_some, forall_exists_index, and_imp]
  intros; subst_vars))

theorem does_plain {j m} (h : plain j = some m) : Does view (ins j) m := by
  unfold plain at h
  split at h
  case h_15 =>
    repeat' split at h
    all_goals first | (cases h; done) | parts h
    · exact movz ‹_› ‹_›
    · exact movn ‹_› ‹_›
    · exact movk ‹_› ‹_›
  case h_16 =>
    repeat' split at h
    all_goals first | (cases h; done) | parts h
    · exact lsr_imm ‹_› ‹_› (by omega) ‹_›
    · exact lsl_imm ‹_› ‹_› (Nat.not_le.1 ‹_›) rfl
    · obtain ⟨rfl, k⟩ := ‹_ = 0 ∧ _›; exact uxt ‹_› ‹_› k
  case h_17 =>
    split at h
    · rename_i k; parts h; cases k.1; exact ror ‹_› ‹_› k.2
    · cases h
  case h_37 =>
    split at h <;> parts h
    · exact vmov ‹_› ‹_›
    · exact vorr ‹_› ‹_› ‹_›
  all_goals try (cases h; done)
  all_goals try (rw [Option.ite_none_right_eq_some] at h; obtain ⟨_, h⟩ := h)
  all_goals try parts h
  all_goals try with_reducible first
    | apply nop <;> assumption | apply ret <;> assumption | apply blr <;> assumption | apply cmp_imm <;> assumption
    | apply cmp_reg <;> assumption | apply add_sp <;> assumption | apply lea_imm <;> assumption | apply add_imm <;> assumption
    | apply lea_reg <;> assumption | apply add_reg <;> assumption | apply mov <;> assumption | apply mvn <;> assumption
    | apply logic_reg <;> assumption | apply logic_imm <;> assumption
   
    | apply udiv <;> assumption | apply lslv <;> assumption | apply lsrv <;> assumption
    | apply mul <;> assumption | apply mulh <;> assumption | apply csel <;> assumption | apply cset <;> assumption
    | apply push_x <;> assumption | apply push_q <;> assumption | apply pop_x <;> assumption | apply ldr <;> assumption
    | apply str <;> assumption | apply ldr_q <;> assumption | apply str_q <;> assumption | apply vadd <;> assumption
    | apply vsub <;> assumption | apply vmul <;> assumption | apply vand <;> assumption | apply veor <;> assumption
    | apply vdup <;> assumption | apply vshl <;> assumption
    | apply vshr <;> assumption | apply ldr_low <;> assumption | apply umov <;> assumption

theorem does {i m} (h : of i = some m) : Does view i m := by
  unfold of at h
  split at h
  case h_2 => cases h
  refine does_ins ‹_› ‹_› ?_
  split at h <;> try rw [‹i.ops = _›]
  · exact does_plain h
  · unfold relative at h
    split at h
    · cases h; exact jump
    · cases h; exact bl
    · parts h; exact bcond ‹_›
    · cases h
  · unfold near at h
    split at h
    · parts h; exact adr ‹_›
    · cases h
  · cases h

end Small.A64
