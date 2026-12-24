import Refine.AllLive.Statement.Link
import Refine.AllLive.Proof.All
import Refine.AllLive.Proof.Bodies
/-! # link.rs: the two hashes, and heads on strings -/
noncomputable section
namespace AllLive.Tie.Link
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust all_live
open Common hiding fixed
open Body (start feed out32 out64)

theorem HEAD_val : link.HEAD = 32#usize := by unfold link.HEAD; rfl
theorem REPLY_val : link.REPLY = 64#usize := by unfold link.REPLY; rfl
theorem first_length (o : Stream) (n : ℕ) : (first o n).length = n := List.length_ofFn
theorem reply_spec (nm : Array U8 64#usize) (i : U16) (k : U8) (asked : Slice U8) :
    link.reply_head nm i k asked ⦃ a => bytes a.val = replyHead (dig nm) i.val k.val (bytes asked.val) ⦄ := by
  unfold link.reply_head
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "reply" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => spec_bind (feed h1 _) fun x2 h2 => spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => spec_mono (out64 h4) fun y hy => ?_
  have e : Fin.ofNat 256 k.val = byte k := Fin.ext (Nat.mod_eq_of_lt (byte k).isLt)
  rw [replyHead, bs_dig, e]
  simpa [le16, u16_to_le] using hy
theorem tag_spec (s : Slice U8) (i : U16) (gid : Array U8 64#usize) {k : Rime.Key} (h : bytes s.val = bs k) :
    link.record_tag s i gid ⦃ a => bytes a.val = recordTag k i.val (dig gid) ⦄ := by
  unfold link.record_tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "record-tag" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => spec_bind (feed h1 _) fun x2 h2 => spec_bind (feed h2 _) fun x3 h3 =>
    spec_mono (out32 h3) fun y hy => ?_
  rw [recordTag, bs_dig, ← h]
  simpa [le16, u16_to_le] using hy
theorem joined_spec (h b : Slice U8) (l : h.val.length ≤ 64) (m : b.val.length ≤ 2 ^ 30) :
    link.joined h b ⦃ v => bytes v.val = bytes h.val ++ bytes b.val ⦄ := by
  have := usize_big
  unfold link.joined
  step as ⟨n, hn⟩
  refine spec_bind (extend_spec _ h (by simp)) fun u eu => spec_mono (extend_spec u b (by simp [eu]; omega)) fun v ev => ?_
  rw [ev, eu]
  simp
theorem begins_spec (m h : Slice U8) : link.begins m h ⦃ b => b ↔ bytes h.val <+: bytes m.val ⦄ := by
  unfold link.begins
  rw [List.prefix_iff_eq_take, bytes_length]
  dsimp only
  split
  · step as ⟨s, es, _⟩
    rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) h () = ok h from rfl, bind_tc_ok, slice_eq, spec_ok,
      decide_eq_true_eq, es, ← bytes_take, bytes_inj]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    exact eq_comm
  · refine (spec_ok _).2 ⟨nofun, fun c => ?_⟩
    have := congrArg List.length c
    rw [List.length_take, bytes_length, bytes_length] at this
    rename_i n
    exact (n (show h.val.length ≤ m.val.length by omega)).elim
/-- A head of 64 bytes before a body. -/
theorem headed {a : Array U8 64#usize} {x : Bytes} (h : bytes a.val = x) (b : Slice U8) (m : b.val.length ≤ 2 ^ 30) :
    link.joined a.to_slice b ⦃ v => bytes v.val = x ++ bytes b.val ⦄ :=
  spec_mono (joined_spec _ b (by simp) m) fun v hv => by rwa [to_slice_val, h] at hv
theorem starts {a : Array U8 64#usize} {x : Bytes} (h : bytes a.val = x) (m : Slice U8) : link.begins m a.to_slice ⦃ b => b ↔ x <+: bytes m.val ⦄ :=
  spec_mono (begins_spec m _) fun v hv => by rwa [to_slice_val, h] at hv
theorem short_length (d : Dig) {k : ℕ} (h : k ≤ 3) : (short d k).length = 32 := by simp [short]; omega
theorem asking_spec (a : Array U8 64#usize) (k : U8) (h : 1 ≤ k.val ∧ k.val ≤ 3) :
    link.asking a k ⦃ s => bytes s.val = short (dig a) k.val ⦄ := by
  unfold link.asking link.REVEAL
  rw [HEAD_val]
  step as ⟨i, ei⟩
  simp only [lift, bind_tc_ok]
  have : (UScalar.cast .Usize i).val = k.val - 1 := by scalar_tac
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) a.to_slice { start := b, «end» := c } ⦃ _ ⦄
  step as ⟨s, es, _⟩
  rw [es, short, bs_dig, ← bytes_drop, ← bytes_take, to_slice_val, List.slice, ec, eb, this, Nat.add_sub_cancel_left]
/-- A call on the head of a request. -/
theorem asked {α : Type} (a : Array U8 64#usize) (k : U8) (h : 1 ≤ k.val ∧ k.val ≤ 3) {f : Slice U8 → Result α} {P : α → Prop}
    (hf : ∀ s : Slice U8, s.val.length ≤ 64 → bytes s.val = short (dig a) k.val → f s ⦃ P ⦄) : (link.asking a k >>= f) ⦃ P ⦄ :=
  spec_bind (asking_spec a k h) fun s hs => hf s (by rw [← bytes_length, hs, short_length (dig a) h.2]; decide) hs
theorem short_le {d : Dig} {k : ℕ} {m : Slice U8} (hk : k ≤ 3) (h : short d k <+: bytes m.val) : 32 ≤ m.val.length := by
  simpa [short_length d hk] using h.length_le
theorem body_spec (m : Slice U8) (h : 32 ≤ m.val.length) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) m { start := 32#usize } ⦃ s => s = body m ⦄ := by
  step as ⟨s, es, _⟩
  exact Slice.ext _ _ (es.trans (Slice.from_val _ _).symm)
theorem bodies_spec (nm : Array U8 64#usize) (k : U8) (asked : Slice U8) (vs : Slice (alloc.vec.Vec U8)) (h : vs.val.length ≤ 25) :
    link.bodies nm k asked vs ⦃ res => if Under (dig nm) k.val (bytes asked.val) vs then ∃ w, res = .Ok w ∧ Stripped vs w.deref
      else res = .Err .Nobody ⦄ := by
  have big := usize_big
  unfold link.bodies link.bodies_loop
  dsimp only
  refine span_loop stepsSize _ (fun n (w : alloc.vec.Vec (alloc.vec.Vec U8)) =>
    (∀ j < n, replyHead (dig nm) (j + 1) k.val (bytes asked.val) <+: (owned vs.val).getD j []) ∧
      owned w.val = ((owned vs.val).take n).map (·.drop 64)) _ _ _ _ ⟨nofun, by simp [owned]⟩ ?_ ?_
  · rintro j it it' w - hj e ⟨p, q⟩
    have hj : j.val < vs.val.length := by simpa using hj
    unfold link.bodies_loop.body
    simp only [e, bind_tc_ok, lift, REPLY_val]
    step as ⟨v, ev⟩
    have : (UScalar.cast .U16 j).val = j.val := by scalar_tac
    step as ⟨i, ei⟩
    refine spec_bind (reply_spec nm i k asked) fun a ha => spec_bind (starts ha _) fun b hb => ?_
    rw [deref_val, ev, ← owned_at _ hj, show i.val = j.val + 1 by omega] at hb
    split
    · have l := (hb.1 ‹_›).length_le
      rw [replyHead, first_length, owned_at _ hj, bytes_length] at l
      have lw : w.val.length ≤ 25 := by have := congrArg List.length q; simp [owned] at this; omega
      step as ⟨v1, e1⟩
      step as ⟨s, es, _⟩
      step as ⟨v2, e2⟩
      step as ⟨o, eo⟩
      refine .inl ⟨_, rfl, fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (p m) fun c => c ▸ hb.1 ‹_›, ?_⟩
      rw [eo, List.take_add_one, List.map_append, ← q, List.getElem?_eq_getElem (owned_length _ ▸ hj)]
      simp [owned, e2, es, e1, bytes_drop]
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg fun u : Under _ _ _ _ => ‹¬ _› (hb.2 (u _ hj))]⟩)
  · rintro it it' w e ⟨p, q⟩
    unfold link.bodies_loop.body
    simp only [e, bind_tc_ok]
    rw [show max (0#usize : Usize).val vs.len.val = vs.val.length by simp] at p q
    rw [List.take_of_length_le (owned_length _).le] at q
    exact (spec_ok _).2 ⟨_, rfl, (if_pos p).mpr ⟨w, rfl, by rwa [Stripped, deref_val]⟩⟩
end AllLive.Tie.Link
