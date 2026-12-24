import Refine.StatelessKeygen.Proof.WriteWire
/-! # The writer of replies -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow

theorem reply_le {a} (h : GoodReply a) : (toReply a).bytes.length ≤ 2 ^ 22 := by
  cases a <;> simp only [toReply, Reply.bytes, List.length_append, le_length, tags_length, bytes_length]
  case Hello => have := Hello.Fits.length_le h; omega
  case Deal d =>
    have := counted_le (l := d.items.val.map toItem) (f := Item.bytes) (n := 1893) (m := 3) (by simpa using h.2.1) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact item_le (h.2.2 a ha)
    have := header_le h.1; omega
  case Accept => have := vectors_le h.2.1 h.2.2; have := h.1; omega
  case Complaint => have := (complaint_le h).2; omega
  case Missing l =>
    have := counted_le (l := toPairs l.val) (f := fun x => n1 x.1 ++ n1 x.2) (n := 2) (m := 12) (by simpa [toPairs] using h.1)
      (by simp)
    omega
  case Forward => have := forward_le h; omega
  case Commit s p =>
    have := flagged_le (x := s.map (bytes ·.val)) (f := id) (n := 3309) fun y hy => by
      obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hy
      simp [h.1 b hb]
    have := vectors_le h.2.1 h.2.2; omega
  case Proof => have := proof_le h; omega
  case Complain l =>
    have := counted_le (l := nats l.val) (f := n1) (n := 1) (m := 4) (by simpa using h.1) (by simp)
    omega
  case ProofSig => have : _ = 3309 := h; omega
  case Ends => have := vector_le h; omega
  case Vector => have := vector_le h; omega
  case Final => have := givens_le h.2; have := h.1; omega
  case Given => have := Given.Fits.length_le h; omega
  case Marks m c l =>
    have := flagged_le (x := m.map fun x => (toList x.1, toCertificate x.2)) (f := fun x => x.1.bytes ++ x.2.bytes)
      (n := 33543) fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hy
        have := list_le (h.1 b hb).1; have := (h.1 b hb).2.length_le
        simp only [List.length_append]; omega
    have := flagged_le (x := c.map fun x => (toList x.1, toSigs x.2)) (f := fun x => x.1.bytes ++ x.2.bytes)
      (n := 28282) fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hy
        have := list_le (h.2.1 b hb).1; have := (h.2.1 b hb).2.length_le
        simp only [List.length_append]; omega
    have := flagged_le (x := l.map fun x => (toList x.1, vectors x.2.1.val, toSigs x.2.2))
      (f := fun x => x.1.bytes ++ counted valueBytes x.2.1 ++ x.2.2.bytes) (n := 224907) fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hy
        have := list_le (h.2.2 b hb).1; have := (h.2.2 b hb).2.2.length_le
        have := vectors_le (h.2.2 b hb).2.1.1.le (h.2.2 b hb).2.1.2
        simp only [List.length_append]; omega
    omega

theorem reply_encode_spec (a) (h : GoodReply a) : keygen.wire.Reply.encode a ⦃ r => bytes r.val = (toReply a).bytes ⦄ := by
  have hl : (toReply a).bytes.length ≤ Usize.max := (reply_le h).trans (le_trans (by norm_num) usize_big)
  unfold keygen.wire.Reply.encode
  cases a <;> simp only []
  case Hello x => exact ((Puts.push 0#u8).bind (hello_puts x)).fresh hl
  case Deal d => exact (((Puts.push 1#u8).bind (dealing_puts d)).of_eq (by simp [toReply, Reply.bytes])).fresh hl
  case Accept s p =>
    exact (((Puts.push 2#u8).bind ((Puts.vec s).bind (points_puts p.deref (by rw [deref_val]; exact fun v hv => (h.2.2 v hv).1)))).of_eq
      (by simp [toReply, Reply.bytes])).fresh hl
  case Complaint c => exact ((Puts.push 3#u8).bind (complaint_puts c (complaint_le h).1)).fresh hl
  case Missing m => exact ((pairs_puts 4#u8 m.deref).of_eq (by simp [toReply, Reply.bytes])).fresh hl
  case Forward w => exact ((Puts.push 5#u8).bind (forward_puts w)).fresh hl
  case Commit s p =>
    have hp := points_puts p.deref (by rw [deref_val]; exact fun v hv => (h.2.2 v hv).1)
    cases s with
    | none => exact (((Puts.push 6#u8).bind ((Puts.push 0#u8).bind hp)).of_eq (by simp [toReply, Reply.bytes, flagged])).fresh hl
    | some s =>
      exact (((Puts.push 6#u8).bind (((Puts.push 1#u8).bind (Puts.vec s)).bind hp)).of_eq
        (by simp [toReply, Reply.bytes, flagged])).fresh hl
  case Proof p t =>
    exact (((Puts.push 7#u8).bind ((proof_puts p h.1 h.2.2).bind (tags_puts t))).of_eq (by simp [toReply, Reply.bytes])).fresh hl
  case Complain p => exact ((provers_puts p.deref).of_eq (by simp [toReply, Reply.bytes])).fresh hl
  case ProofSig s => exact ((Puts.push 9#u8).bind (Puts.vec s)).fresh hl
  case Ends v t => exact (tagged_vector_puts 10#u8 v t h.1).fresh hl
  case Vector v t => exact (tagged_vector_puts 11#u8 v t h.1).fresh hl
  case Final s g =>
    exact (((Puts.push 12#u8).bind ((Puts.vec s).bind (givens_puts g.deref))).of_eq (by simp [toReply, Reply.bytes])).fresh hl
  case Given g => exact ((Puts.push 13#u8).bind (given_puts g)).fresh hl
  case Marks m c l =>
    exact (((Puts.push 14#u8).bind ((mark_puts m).bind ((shown_list_puts c).bind
      (last_shown_puts l fun y hy v hv => ((h.2.2 y hy).2.1.2 v hv).1)))).of_eq (by simp [toReply, Reply.bytes])).fresh hl
theorem reply_named_spec (a) (v : Std.Array U8 64#usize) (h : GoodReply a) :
    keygen.wire.Reply.named a v ⦃ r => bytes r.val = bytes v.val ++ (toReply a).bytes ⦄ := by
  obtain ⟨w, ew, e⟩ := spec_imp_exists (reply_encode_spec a h)
  have := reply_le h; have := usize_big
  unfold keygen.wire.Reply.named
  simp only [lift, bind_tc_ok, to_vec_eq, ew]
  refine spec_mono (Puts.vec w ⟨v.to_slice⟩ ?_) fun r er => ?_
  · rw [e]; simp [alloc.vec.Vec.val]; omega
  · rw [er, e]; simp [alloc.vec.Vec.val]

end Refine.StatelessKeygen
