import Aggregate.Outer.Proof.MessageClaim.Top
import Refine.Aggregate.Proof.Messages.Listed
import Refine.Aggregate.Proof.OracleBytes
import Refine.Aggregate.Statement.Calls
open aggregate_verify.api.message aggregate_verify.header aggregate_verify.pair_list

namespace Refine.Aggregate
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate

theorem allM_eq {T : Type} (eq : T → T → Result Bool) (h : ∀ x y, eq x y ⦃ b => b = true → x = y ⦄) :
    ∀ l1 l2 : List T, l1.length = l2.length →
      List.allM (fun xy : T × T => eq xy.1 xy.2) (l1.zip l2) ⦃ b => b = true → l1 = l2 ⦄
  | [], [], _ => by simp only [List.zip_nil_left, List.allM]; exact (spec_ok _).2 (by simp)
  | x :: xs, y :: ys, e => by
    simp only [List.zip_cons_cons, List.allM]
    refine spec_bind (h x y) fun b hb => ?_
    cases b with
    | true => exact spec_mono (allM_eq eq h xs ys (by simpa using e)) fun r h' hr => by rw [hb rfl, h' hr]
    | false => exact (spec_ok _).2 (by simp)
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e

theorem vec_eq {T : Type} (i : core.cmp.PartialEq T T) (h : ∀ x y, i.eq x y ⦃ b => b = true → x = y ⦄)
    (a b : alloc.vec.Vec T) : alloc.vec.partial_eq.PartialEqVec.eq i a b ⦃ r => r = true → a = b ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact spec_mono (allM_eq i.eq h a.val b.val ‹_›) fun r h e => (alloc.vec.Vec.eq_iff _ _).2 (h e)
  · simp

theorem array_eq {T : Type} {N : Usize} (i : core.cmp.PartialEq T T)
    (h : ∀ x y, (do let b ← i.ne x y; ok (decide ¬ b = true)) ⦃ b => b = true → x = y ⦄) (a b : Array T N) :
    core.array.equality.PartialEqArray.eq i a b ⦃ r => r = true → a = b ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp)]
  exact spec_mono (allM_eq _ h a.val b.val (by simp)) fun r h e => Aeneas.Std.Array.ext _ _ (h e)

theorem ne8 (x y : U8) : (do let b ← core.cmp.PartialEqU8.ne x y; ok (decide ¬ b = true)) ⦃ b => b = true → x = y ⦄ := by
  simpa [liftFun2] using UScalar.eq_of_val_eq
theorem ne64 (x y : U64) : (do let b ← core.cmp.PartialEqU64.ne x y; ok (decide ¬ b = true)) ⦃ b => b = true → x = y ⦄ := by
  simpa [liftFun2] using UScalar.eq_of_val_eq
theorem eq32 (x y : U32) : core.cmp.PartialEqU32.eq x y ⦃ b => b = true → x = y ⦄ := by simp [liftFun2]
theorem eq64 (x y : U64) : core.cmp.PartialEqU64.eq x y ⦃ b => b = true → x = y ⦄ := by simp [liftFun2]

theorem formed_eq (a b : Message) :
    Message.Insts.CoreCmpPartialEqMessage.eq a b ⦃ r => r = true → msgOf a = msgOf b ⦄ := by
  unfold Message.Insts.CoreCmpPartialEqMessage.eq
  split
  · rename_i e
    refine spec_bind (array_eq _ ne64 _ _) fun r _ => ?_
    split
    · exact spec_mono (array_eq _ ne8 _ _) fun r h hr => by rw [msgOf, msgOf, e, h hr]
    · simp
  · simp

theorem all_equal_spec (l : messages.MessageList) (h : MessageListOk l) (m : Message) :
    l.all_equal m ⦃ r => r = true → messagesOf l = List.replicate l.count.val (msgOf m) ⦄ := by
  unfold messages.MessageList.all_equal
  refine spec_bind (Messages.message_spec l 0#usize h) fun o ho => ?_
  cases o with
  | none => simp
  | some first =>
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    split
    · rename_i e
      refine spec_mono (formed_eq first m) fun r hr t => ?_
      have s : (packedOf l).starts = [] := by simpa [packedOf, nats] using e
      have z : messagesOf l = List.replicate l.count.val (runOf (packedOf l).code 0) := by simp [messagesOf, s]
      have f := ho.1
      rw [z] at f ⊢
      rw [← hr t]
      obtain ⟨_, f⟩ := List.getElem?_eq_some_iff.1 f.symm
      rw [← f, List.getElem_replicate]
    · simp

theorem pairList_eq (a b : PairList) (ha : MessageListOk a.val.messages) (hb : MessageListOk b.val.messages) :
    PairList.Insts.CoreCmpPartialEqPairList.eq a b ⦃ r => r = true →
      messagesOf a.val.messages = messagesOf b.val.messages ⦄ := by
  show Inner.Insts.CoreCmpPartialEqInner.eq a.val b.val ⦃ _ ⦄
  unfold Inner.Insts.CoreCmpPartialEqInner.eq
  refine spec_bind (vec_eq _ eq32 _ _) fun r _ => ?_
  split
  · unfold messages.MessageList.Insts.CoreCmpPartialEqMessageList.eq Pair.Insts.CoreCmpPartialEqPair.eq
    simp only [liftFun2, bind_tc_ok]
    split
    · refine spec_mono (vec_eq _ eq64 _ _) fun r h hr => MessageClaim.message_code _ _ ha.fits hb.fits ?_
      rw [← ha.code, ← hb.code]
      exact congrArg (fun v : alloc.vec.Vec U64 => bvs v.val) (h hr)
    · simp
  · simp

theorem zip_replicate {α β : Type} (l : List α) (x : β) : l.zip (List.replicate l.length x) = l.map (·, x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem compared : Compared := by
  intro s t hs ht
  unfold signers.Signers.Insts.CoreCmpPartialEqSigners.eq Id.Insts.CoreCmpPartialEqId.eq
  refine spec_bind (array_eq _ ne64 _ _) fun r h1 => ?_
  split
  swap
  · simp
  refine spec_bind (vec_eq _ eq64 _ _) fun r' h2 => ?_
  split
  swap
  · simp
  have e1 := h1 ‹_›
  have e2 := h2 ‹_›
  obtain ⟨i1, g1, b1, w1, t1⟩ := s
  obtain ⟨i2, g2, b2, w2, t2⟩ := t
  dsimp only at e1 e2
  subst e1 e2
  unfold signers.same
  cases g1 <;> cases g2 <;> simp only [PairList.messages, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    shownOf, true_and]
  · exact spec_mono (formed_eq _ _) fun r h hr => by rw [h hr]
  · exact spec_mono (all_equal_spec _ ht.2.1 _) fun r h hr => by rw [h hr, ← ht.2.2, zip_replicate]
  · exact spec_mono (all_equal_spec _ hs.2.1 _) fun r h hr => by rw [h hr, ← hs.2.2, zip_replicate]
  · exact spec_mono (pairList_eq _ _ hs.2.1 ht.2.1) fun r h hr => by rw [h hr]

theorem bytesOf_getD (d : Word) : ∀ (l : List Word) (i : ℕ), i < 8 * l.length →
    (bytesOf l)[i]? = some (Fin.ofNat 256 ((l.getD (i / 8) d).val / 256 ^ (i % 8)))
  | [], _, h => by simp at h
  | w :: l, i, h => by
    rw [show bytesOf (w :: l) = le 8 w.val ++ bytesOf l from rfl]
    by_cases c : i < 8
    · rw [List.getElem?_append_left (by simpa using c), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      simp [le, c]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 c)
      rw [List.getElem?_append_right (by simp), Oracle.le_length, Nat.add_sub_cancel,
        bytesOf_getD d l j (by simp at h; omega), Nat.add_div_right _ (by norm_num), Nat.add_mod_right]
      rfl

theorem written : Written := by
  intro id
  unfold Id.to_bytes
  refine spec_mono (Rust.from_fn_spec 64#usize _ id
    (fun j (x : U8) => x.val = id.val[j / 8]!.val / 256 ^ (j % 8) % 256) fun i hi => ?_) fun a ha => ?_
  · show Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut id i ⦃ _ ⦄
    unfold Id.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    step as ⟨q, hq⟩
    step as ⟨w, hw⟩
    step as ⟨m, hm⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok, spec_ok, and_true]
    rw [UScalar.cast_val_eq, hv, hw, hk, hm, Nat.shiftRight_eq_div_pow, pow_mul, ← hq, getElem!_pos]
    rfl
  · refine List.ext_getElem? fun j => ?_
    by_cases c : j < 64
    · have l8 : id.val.length = 8 := by simp
      rw [bytesOf_getD 0 _ j (by simpa using c), bytes, List.getElem?_map, List.getElem?_eq_getElem (by simpa using c)]
      refine congrArg some (Fin.ext ?_)
      have := ha j (by simpa using c)
      rw [getElem!_pos a.val j (by simpa using c), getElem!_pos id.val (j / 8) (by omega)] at this
      simp [this, wds, List.getD_eq_getElem?_getD, show j / 8 < 8 by omega]
    · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none (by simp; omega)]

end Refine.Aggregate
