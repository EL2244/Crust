import Refine.Aggregate.Proof.Messages.Digest
import Refine.Aggregate.Proof.Messages.Table
import Refine.Aggregate.Proof.Tests.Point
open Refine.Aggregate.Field aggregate_verify.forms.two_layer aggregate_verify.forms.two_layer.Picked.Insts aggregate_verify.messages

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Refine.Aggregate.Messages

theorem new_ok (ctx msg : Slice U8) : api.message.Message.new ctx msg
    ⦃ r => ∀ m, r = .Ok m → MessageOk m ∧ m.len.val = 2 + ctx.length + msg.length ⦄ := by
  refine spec_mono (formed_new_spec ctx msg) ?_
  rintro _ h m rfl
  obtain ⟨-, a, b⟩ := h
  refine ⟨a, ?_⟩
  rw [← a.length, b]
  simp; omega
theorem zero_ok : field.E.ZERO 4#usize ⦃ _ => True ⦄ := spec_mono E_ZERO_spec fun _ _ => trivial
theorem add_assign_ok (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithAddAssignE.add_assign a b ⦃ _ => True ⦄ :=
  spec_mono (E_add_assign_spec a b) fun _ _ => trivial
theorem eq_ok (a b : field.E 4#usize) : field.E.Insts.CoreCmpPartialEqE.eq a b ⦃ _ => True ⦄ :=
  spec_mono (E_eq_spec a b) fun _ _ => trivial

def Takes (sp ln : ℕ) (l : MessageList) : Prop := MessageListOk l ∧ 0 < l.count.val ∧ l.count.val + sp ≤ 2 ^ ln

def Owned (P : MessageList → Prop) (r : Picked) : Prop := ∃ l, r = .Own l ∧ P l
@[simp] theorem owned_own (P : MessageList → Prop) (l) : Owned P (.Own l) ↔ P l :=
  ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨l, rfl, h⟩⟩
def held : Picked → MessageList
  | .Own l => l
  | .Whole s => s.val.messages

theorem digests_ok (salt : Array U64 7#usize) (lists : Slice Picked) (h : ∀ r ∈ lists.val, Owned MessageListOk r) :
    messages.digests CoreBorrowBorrowMessageList salt lists
      ⦃ r => ∃ v, r = some v ∧ v.val.length = lists.length ⦄ := by
  refine spec_mono (digests_of _ _ salt lists held (fun b hb => by obtain ⟨l, rfl, o⟩ := h b hb; exact ⟨rfl, o⟩)
    fun _ => rfl) ?_
  rintro _ ⟨v, rfl, hv⟩
  exact ⟨v, rfl, by simpa using congrArg List.length hv⟩

theorem mul_ok (a b : field.E 4#usize) : field.E.Insts.CoreOpsArithMulEE.mul a b ⦃ _ => True ⦄ :=
  spec_mono (E_mul_spec a b) fun _ _ => trivial
theorem eq_table_ok (r : Slice (field.E 4#usize)) (s : field.E 4#usize) (h : r.length ≤ 31) :
    field.eq_table r s ⦃ _ => True ⦄ := spec_mono (eq_table_spec r s h) fun _ _ => trivial
theorem row_new_ok (row : Slice (field.E 4#usize)) : messages.Row.new row ⦃ x => ∃ r, RowOk x r ⦄ :=
  spec_mono (row_new_spec row) fun _ h => ⟨_, h⟩
theorem row_at_ok (x : messages.Row) (w : Array U64 27#usize) (h : ∃ r, RowOk x r) :
    messages.Row.«at» x w ⦃ _ => True ⦄ := spec_mono (row_at_spec x w _ h.choose_spec) fun _ _ => trivial

theorem table_by_ok (ln : Usize) (of : Slice Usize) (p : Slice (field.E 4#usize)) (hof : nats of.val = [0, 1, 2, 3])
    (h : ln.val ≤ 12) (hp : p.length = 49) : messages.table_by messages.TIE_STACK ln of p
      ⦃ r => ∃ w slot row, r = some (w, slot, row) ∧ slot.length = ln.val ⦄ := by
  have l : of.length = 4 := by simpa using congrArg List.length hof
  unfold messages.TIE_STACK
  refine spec_mono (table_by_spec _ ln of p (by omega) (by simp [hof]) (by simp; omega) (by simp) (by simp [hp])) ?_
  rintro _ ⟨w, slot, row, rfl, -, a, -⟩
  exact ⟨w, slot, row, rfl, a⟩

theorem table_with_ok (spare ln : Usize) (lists : Slice Picked) (of : Slice Usize) (p : Slice (field.E 4#usize))
    (hsp : spare.val ≤ 64) (hl : lists.length = 4) (hT : ∀ r ∈ lists.val, Owned (Takes spare.val ln.val) r)
    (hof : nats of.val = [0, 1, 2, 3]) (h6 : 6 ≤ ln.val) (h : ln.val ≤ 12) (hp : p.length = 49) :
    messages.table_with CoreBorrowBorrowMessageList spare
      messages.TIE_STACK ln lists of p ⦃ _ => True ⦄ := by
  have l : of.length = 4 := by simpa using congrArg List.length hof
  unfold messages.TIE_STACK
  refine spec_mono (table_with_spec _ spare _ ln lists of p (fun q => (lists.val[q]?.map fun r => messagesOf (held r)).getD [])
    hsp (fun q hq => ?_) (by omega) (by omega) (by simp [hof, hl]) h6 (by omega) (by simp; omega) (by simp) (by simp [hp]))
    fun _ _ => trivial
  obtain ⟨x, e, a, b, c⟩ := hT _ (List.getElem_mem hq)
  exact ⟨x, by rw [e]; rfl, a, by simp [hq, e, held], b, c⟩

end Refine.Aggregate.Load.Tie
