import Refine.MoulinUnaided.Proof.SignSteps
/-! # The forms of M', and the bytes of a mark -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

theorem strong_iff (r : Bytes) : Strong r ↔ 11 ≤ r.length ∧ r.take 10 = [6, 9, 96, 134, 72, 1, 101, 3, 4, 2] ∧
    ((r.getD 10 0).val, r.length - 11) ∈ [(2, 48), (3, 64), (9, 48), (10, 64), (12, 64)] := by
  refine ⟨fun ⟨i, d, e, h⟩ => by subst e; exact ⟨by simp, rfl, by simpa using h⟩, fun ⟨l, e, h⟩ => ⟨r.getD 10 0, r.drop 11, ?_, by simpa using h⟩⟩
  conv_lhs => rw [← List.take_append_drop 10 r, e, List.drop_eq_getElem_cons (by omega : 10 < r.length)]
  rw [List.getD_eq_getElem _ _ (by omega : 10 < r.length)]; rfl
theorem framed_iff (m : Bytes) : Framed m ↔ 2 ≤ m.length ∧ (m.getD 1 0).val ≤ m.length - 2 ∧
    (m.getD 0 0 = 0 ∨ m.getD 0 0 = 1 ∧ Strong (m.drop (2 + (m.getD 1 0).val))) := by
  constructor
  · rintro ⟨t, c, r, l, rfl, h⟩
    have v : c.length % 256 = c.length := Nat.mod_eq_of_lt (by omega)
    refine ⟨by simp, by simp [v], ?_⟩
    simpa [v, Nat.add_comm 2, List.drop_succ_cons] using h
  · match m with
    | t :: n :: x =>
      rintro ⟨-, l, h⟩
      have l : n.val ≤ x.length := by simpa using l
      have e : (x.take n.val).length = n.val := by simp [l]
      exact ⟨t, x.take n.val, x.drop n.val, by omega, by simp [e], by simpa [Nat.add_comm 2, List.drop_succ_cons] using h⟩
    | [] | [_] => exact fun h => absurd h.1 (by simp)
theorem getD_bytes (l : List U8) {i} (h : i < l.length) : (bytes l).getD i 0 = byte l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [bytes]
variable [X : Ext]
theorem strong_spec (m : Slice U8) : sign.strong m ⦃ r => r = true ↔ Strong (bytes m.val) ⦄ := by
  unfold sign.strong
  rw [strong_iff, bytes_length]
  dsimp only
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun c => by scalar_tac)
  have l : 11 ≤ m.val.length := by scalar_tac
  step as ⟨s, es, _⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have same : b = true ↔ (bytes m.val).take 10 = [6, 9, 96, 134, 72, 1, 101, 3, 4, 2] := by
    rw [hb, es, ← bytes_take, show ([6, 9, 96, 134, 72, 1, 101, 3, 4, 2] : Bytes) = bytes sign.HASHES.to_slice.val by unfold sign.HASHES; rfl]
    exact ⟨fun e => by rw [← e]; simp [List.slice], fun e => by rw [← bytes_injective e]; simp [List.slice]⟩
  split
  swap
  · exact (spec_ok _).2 (iff_of_false nofun fun c => ‹¬ _› (same.2 c.2.1))
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  rw [and_iff_right l, and_iff_right (same.1 ‹_›), getD_bytes _ (by omega), ← ei, byte_val, show m.val.length - 11 = n.val by scalar_tac]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  split_ifs <;> refine (spec_ok _).2 ?_ <;> simp only [decide_eq_true_eq, true_iff, Bool.false_eq_true, false_iff] <;> scalar_tac
theorem framed_spec (m : Slice U8) : sign.framed m ⦃ r => r = true ↔ Framed (bytes m.val) ⦄ := by
  have big := usize_big
  unfold sign.framed
  rw [framed_iff, bytes_length]
  dsimp only
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun c => by scalar_tac)
  have l : 2 ≤ m.val.length := by scalar_tac
  rw [getD_bytes _ (by omega : 0 < m.val.length), getD_bytes _ (by omega : 1 < m.val.length), and_iff_right l]
  simp only [Fin.ext_iff, byte_val, Fin.val_zero, Fin.val_one]
  step as ⟨a, ea⟩
  rw [← ea]
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun c => by rcases c.2 with e | ⟨e, -⟩ <;> scalar_tac)
  step as ⟨n, en⟩
  step as ⟨b, eb⟩
  rw [← eb]
  simp only [Std.lift, bind_tc_ok]
  have cast : (UScalar.cast .Usize b).val = b.val := by scalar_tac
  split
  · exact (spec_ok _).2 (iff_of_false nofun fun c => by have := c.1; scalar_tac)
  have fit : b.val ≤ m.val.length - 2 := by scalar_tac
  step as ⟨a', ea'⟩
  obtain rfl : a = a' := ea.trans ea'.symm
  split
  · exact (spec_ok _).2 (iff_of_true rfl ⟨fit, .inl (by scalar_tac)⟩)
  step as ⟨b', eb'⟩
  obtain rfl : b = b' := eb.trans eb'.symm
  step as ⟨k, ek⟩
  step as ⟨s, es, _⟩
  refine spec_mono (strong_spec s) fun r hr => ?_
  rw [hr, es, bytes_drop, ek, cast, and_iff_right fit]
  exact ⟨fun h => .inr ⟨by scalar_tac, h⟩, fun h => h.elim (fun _ => by scalar_tac) (·.2)⟩
theorem mark_bytes_spec (f : Slice U8) (i : U8) (h : f.val.length ≤ 65) :
    share.mark_bytes f i ⦃ v => bytes v.val = markOf (bytes f.val) i.val ⦄ := by
  have big := usize_big
  unfold share.mark_bytes
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec _ f (by simp [alloc.slice.Slice.into_vec]; omega)) fun v hv => ?_
  have : v.val.length < Usize.max := by simp [hv, alloc.slice.Slice.into_vec]; omega
  step as ⟨u, hu⟩
  rw [hu, hv, markOf, le_one, byte_ofNat]
  simp [alloc.slice.Slice.into_vec, bytes]; rfl
theorem mark_fits (x : share.Mark) (f : Slice U8) (i : U8) (h : f.val.length ≤ 65) :
    share.Mark.fits x f i ⦃ r => r = true ↔ bytes x.bytes.val = markOf (bytes f.val) i.val ⦄ := by
  unfold share.Mark.fits
  refine spec_bind (mark_bytes_spec f i h) fun v hv => spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, deref_val, deref_val, ← hv]
  exact ⟨congrArg _, fun e => bytes_injective e⟩
/-- The index of a signer in a session with no new parties. -/
theorem signer_index {c ch} (h : ChannelIs c ch) (alone : ch.parties.new = 0) (p : ch.party) :
    channel.Channel.index c ⦃ i => i.val = ch.parties.signers.getD ch.place 0 ⦄ := by
  have pa : PartiesAre c.parties ch.parties := ⟨h.parties, h.fine⟩
  have lt : ch.place < ch.parties.signers.length := by simpa [Parties.places, alone] using (h.keys p).1
  unfold channel.Channel.index parties.Parties.index
  refine spec_bind (is_new_spec pa _) fun b hb => ?_
  rw [if_neg (by rw [hb, h.place]; exact Nat.not_le.2 lt)]
  have := pa.signers; have := h.place
  step as ⟨z, hz⟩
  rw [← h.parties, ← h.place, hz]
  simp only [partiesOf, nats]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
/-- The two tests at the head of sign. -/
theorem consent_spec {α : Type} (x : α) (s m : Slice U8) (v : alloc.vec.Vec U8) {b} (hb : b = true ↔ Framed (bytes m.val)) :
    (if b then do let b2 ← channel.same s v.deref; ok (x, b2) else ok (x, false) : Result (α × Bool)) ⦃ r =>
      r.1 = x ∧ (r.2 = true ↔ Framed (bytes m.val) ∧ bytes s.val = bytes v.val) ⦄ := by
  split
  · refine spec_bind (same_spec _ _) fun c hc => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [hc, deref_val, and_iff_right (hb.1 ‹_›)]
    exact ⟨congrArg _, fun e => bytes_injective e⟩
  · exact (spec_ok _).2 ⟨rfl, iff_of_false nofun fun c => ‹¬ _› (hb.2 c.1)⟩
end Refine.MoulinUnaided.Wire
