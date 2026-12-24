import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Messages.MathWords
import Refine.Aggregate.Proof.Std
open Aggregate.Iop.MessageClaim Refine.Aggregate aggregate_verify.messages aggregate_verify.pair_list

namespace Aggregate.Reader
open Aeneas Aeneas.Std Aggregate.Iop Refine.Aggregate.Codes aggregate_verify

@[simp] theorem _root_.Refine.Aggregate.bvs_length (l : List U64) : (bvs l).length = l.length := by simp [bvs]
@[simp] theorem _root_.Refine.Aggregate.nats_length (l : List Usize) : (nats l).length = l.length := by simp [nats]
@[simp] theorem _root_.Refine.Aggregate.listOf_length (l : MessageList) : (messagesOf l).length = l.count.val := by simp [messagesOf]

theorem _root_.Refine.Aggregate.MessageOk.length {m : api.message.Message} (h : MessageOk m) : (_root_.Refine.Aggregate.msgOf m).length = m.len.val := by
  have := h.len
  have h2 : m.mprime.val.length = 208 := by simp
  simp [_root_.Refine.Aggregate.msgOf]; omega

theorem _root_.Refine.Aggregate.runOf_eq {code : List W} {s : ℕ} {m : List (Fin 256)} (h : RunAt code s m) : runOf code s = m := by
  apply List.ext_getElem
  · rw [runOf, List.length_map, List.length_range, h.len]
  · intro p h1 h2
    have hb := h.body (p / 8) (by unfold nw; omega)
    have := bodyW_byte m (p / 8) (p % 8) (by omega)
    simp only [runOf, List.getElem_map, List.getElem_range, hb]
    apply Fin.ext
    rw [Fin.val_ofNat, this, Nat.div_add_mod, List.getD_eq_getElem _ _ h2]

theorem _root_.Refine.Aggregate.listOf_eq {l : MessageList} {R : MsgList} (h : (packedOf l).Ok R) : messagesOf l = R := by
  apply List.ext_getElem
  · rw [listOf_length]; exact h.count
  · intro i h1 h2
    simp only [messagesOf, List.getElem_map, List.getElem_range]
    rw [runOf_eq (h.run i h2), List.getD_eq_getElem _ _ h2]

theorem _root_.Refine.Aggregate.listedOk_of {l : MessageList} {R : MsgList} (h : (packedOf l).Ok R) :
    MessageListOk l ∧ messagesOf l = R := ⟨by rw [MessageListOk, listOf_eq h]; exact h, listOf_eq h⟩

theorem _root_.Refine.Aggregate.MessageListOk.code {l : MessageList} (h : MessageListOk l) : bvs l.code.val = MessageClaim.code (messagesOf l) :=
  PackedList.Ok.code h

theorem _root_.Refine.Aggregate.PairListOk.fst {s : PairList} (h : PairListOk s) : (pairsOf s).map Prod.fst = indicesIn s :=
  List.map_fst_zip (by simp [h.count])
theorem _root_.Refine.Aggregate.PairListOk.snd {s : PairList} (h : PairListOk s) : (pairsOf s).map Prod.snd = messagesOf s.val.messages :=
  List.map_snd_zip (by simp [h.count])

end Aggregate.Reader
