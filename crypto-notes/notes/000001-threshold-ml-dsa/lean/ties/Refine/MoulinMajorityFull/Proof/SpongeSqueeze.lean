import Refine.MoulinMajorityFull.Proof.SpongeClaim
import Refine.MoulinMajorityFull.Proof.SpongeSoak
open Rust moulin_majority_full
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full_hash Refine.MoulinMajorityFull.Turns
open Common (Bytes)
open Refine.MoulinMajorityFull.Keccak.Spec hiding State leftEncode
variable {r : ℕ} {s : moulin_majority_full_hash.hash.Sponge} {M : Bytes} {x : State × ℕ}

theorem Holds.coming (h : Holds s r x) : Keccak.coming s = flow r x.1 := by rw [← h.rate, ← h.state]; rfl
theorem finish_spec (hr : Rate r) (h : Holds s r (taken r M)) (rate : Usize) (e : rate.val = r) (d : U8)
    (hd : BitVec.ofNat 64 (byte d + 0x80 : Fin 256) = BitVec.ofNat 64 (byte d) ^^^ BitVec.ofNat 64 (0x80 : Fin 256)) :
    hash.Sponge.finish s d ⦃ t => Formed t ∧ read t = hash.opened rate (sponge r (byte d) M) ⦄ := by
  have lt := taken_lt hr M
  obtain ⟨r8, r0, r1⟩ := hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold hash.Sponge.finish hash.Stream.new
  simp only [own_deref_mut, own_deref, own_new, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, _, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨y, back, hy, hback⟩
  step as ⟨i7, _, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have len : (back (y ^^^ i3)).val.length = 25 := by simp [hback, h2]
  step as ⟨z, back', hz, hback'⟩
  step as ⟨v, hv, hl⟩
  have one : lanes (back (y ^^^ i3)).val = xorByte (taken r M).1 (taken r M).2 (byte d) := by
    rw [hback, alloc.vec.Vec.set_val_eq, hy, ← getElem!_pos s.state.val, e4, h4,
      lanes_byte h2 (by omega) d (e3.trans (by rw [e2, e1, h4])), h3]
  have two : lanes (back' (z ^^^ i7)).val = xorByte (lanes (back (y ^^^ i3)).val) (r - 1) (byte 128#u8) := by
    rw [hback', alloc.vec.Vec.set_val_eq, hz, ← getElem!_pos (back (y ^^^ i3)).val, show i9.val = (r - 1) / 8 by omega,
      lanes_byte len (by omega) 128#u8 (by rw [show (r - 1) % 8 = 7 by omega]; exact e7)]
  have holds : Holds ⟨back' (z ^^^ i7), s.rate, s.rate⟩ r (_, r) := ⟨h1, by simp [hback', len], two, h1⟩
  refine ⟨⟨holds.words, hl, h1 ▸ r8, h1 ▸ r0, h1 ▸ r1, .inl rfl⟩, ?_⟩
  rw [read, holds.coming, one, sponge_flow (by omega) _ hd, hash.opened]
  congr 1
  · exact congrArg _ (h1.trans e.symm)
  · exact alloc.vec.Vec.ext _ _ (by simp [hv, h1, e])
  · exact UScalar.eq_of_val_eq (hl.trans (h1.trans e.symm))

theorem word_bytes {l : List U64} {i : ℕ} (hi : i < 25) :
    bytes (core.num.U64.to_le_bytes l[i]!).val = Xof.first (Xof.past (readByte (lanes l)) (8 * i)) 8 := by
  refine ((congrArg bytes (Array.from_val ..)).trans (toLE 8 l[i]!.bv)).trans (List.map_congr_left fun k hk => ?_)
  have := List.mem_range.1 hk
  rw [Xof.past, readByte, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega,
    lane_lanes _ hi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl
theorem refill_code {t : moulin_majority_full_hash.hash.Stream} (h : Formed t) : moulin_majority_full_hash.hash.Stream.refill t ⦃ t' => Formed t' ∧ t'.at.val = 0 ∧ t'.sponge.at.val = 0 ∧
    coming t'.sponge = (coming t.sponge).past t.held.val.length ∧ bytes t'.held.val = (coming t.sponge).first t.held.val.length ⦄ := by
  obtain ⟨h1, h2, r8, r0, r1, -⟩ := h
  have old : Holds t.sponge t.sponge.rate.val (lanes t.sponge.state.val, t.sponge.at.val) := ⟨rfl, h1, rfl, rfl⟩
  generalize t.sponge.rate.val = r at *
  unfold moulin_majority_full_hash.hash.Stream.refill hash.Stream.refill_loop
  refine spec_bind (permuted_spec old) fun s hs => ?_
  simp only [own_deref, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : 8 * n.val = r := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn; omega
  refine spec_bind (span_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length = r ∧
    bytes (v.val.take (8 * k)) = Xof.first (readByte (lanes s.state.val)) (8 * k))
    (fun y => y.1 = s ∧ y.2.val.length = r ∧ bytes y.2.val = Xof.first (readByte (lanes s.state.val)) r)
    _ _ _ (Nat.zero_le _) ⟨h2, rfl⟩ ?_ ?_) ?_
  · rintro i it it' v hi e ⟨v1, v2⟩
    have := hs.words
    simp only [hash.Stream.refill_loop.body, e, own_deref, own_deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨o, back, o1, o2, o3⟩
    step as ⟨w, hw⟩
    simp only [Std.lift, bind_tc_ok]
    have : o.length = (core.num.U64.to_le_bytes w).to_slice.length := by rw [o2]; simp; omega
    step as ⟨s4, e4⟩
    have l4 : s4.val.length = 8 := by simp [e4]
    have set : (back s4).val = v.val.setSlice! i1.val s4.val := by rw [o3]; exact Slice.setSlice!_val ..
    refine ⟨_, rfl, by simp [set, v1], ?_⟩
    rw [Nat.mul_add_one, first_add, ← v2, ← word_bytes (i := i.val) (by omega), getElem!_pos s.state.val _ (by omega), ← hw, ← Array.val_to_slice, ← e4,
      ← bytes_append, set]
    simp only [List.setSlice!, e1]
    rw [show min s4.val.length (v.val.length - 8 * i.val) = s4.val.length by omega, List.take_length,
      List.take_left' (by simp; omega)]
  · rintro it it' v e ⟨v1, v2⟩
    simp only [hash.Stream.refill_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, v1, by rwa [hn, ← v1, List.take_length, v1] at v2⟩
  · rintro ⟨_, v⟩ ⟨rfl, v1, v2⟩
    refine (spec_ok _).2 ⟨⟨hs.words, v1.trans hs.rate.symm, hs.rate ▸ r8, hs.rate ▸ r0, hs.rate ▸ r1, .inr hs.place⟩, rfl, hs.place, ?_, ?_⟩
    · rw [hs.coming, old.coming, h2, flow_past (by omega)]
    · rw [v2, old.coming, h2, hs.state]
      exact first_congr fun i hi => (flow_first hi).symm
theorem digest_spec {t : moulin_majority_full_hash.hash.Stream} (h : Formed t) (e : t.at.val = 72) (e' : t.held.val.length = 72) :
    moulin_majority_full_hash.hash.Stream.bytes 64#usize t ⦃ y => bytes y.1.val = (coming t.sponge).first 64 ⦄ := by
  obtain ⟨t', run, -, a0, -, -, held⟩ := spec_imp_exists (refill_code h)
  have l' := length_of_first held
  rw [e'] at held l'
  have part (o : Slice U8) (ho : o.val.length = 64) : moulin_majority_full_hash.hash.Stream.part t o 0#usize ⦃ y => y.1.val = 64 ∧
      bytes y.2.2.val = (coming t.sponge).first 64 ⦄ := by
    unfold moulin_majority_full_hash.hash.Stream.part
    simp only [own_deref, bind_tc_ok, if_pos (show t.at = alloc.vec.Vec.len t.held by scalar_tac), run]
    step as ⟨wanted, hw⟩
    step as ⟨left, hl⟩
    rw [if_pos (by scalar_tac), bind_tc_ok]
    have hw : wanted.val = 64 := by scalar_tac
    step as ⟨i3, h3⟩
    step as ⟨a, back, o1, o2, o3⟩
    step as ⟨i4, h4⟩
    step as ⟨s1, e1, e2⟩
    have : a.length = s1.length := by rw [o2, e2]; scalar_tac
    step as ⟨s2, e3⟩
    step as ⟨i5, h5⟩
    have l2 : s2.val.length = 64 := by rw [e3]; exact e2.trans (by omega)
    refine ⟨hw, ?_⟩
    rw [o3, Slice.setSlice!_val, List.setSlice!, ho, l2, e3, e1, h4, a0, hw]
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, min_self, Nat.zero_add, List.drop_of_length_le ho.le,
      List.append_nil, List.slice, List.drop_zero, List.take_take, bytes_take, held]
    rw [show 72 = 64 + 8 from rfl, first_add, List.take_left' (first_length ..)]
  unfold moulin_majority_full_hash.hash.Stream.bytes moulin_majority_full_hash.hash.Stream.fill moulin_majority_full_hash.hash.Stream.read moulin_majority_full_hash.hash.Stream.read_loop
  simp only [own_deref, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨o, back, o1, o2⟩
  have ho : o.val.length = 64 := by rw [o1]; exact Array.length_eq _
  refine spec_bind (loop.spec_decr_nat (fun y => 64 - y.2.2.val) (fun y => y = (t, o, 0#usize) ∨
    y.2.2.val = 64 ∧ bytes y.2.1.val = (coming t.sponge).first 64) (fun y => bytes y.2.val = (coming t.sponge).first 64) _ _ ?_
    (.inl rfl)) ?_
  · rintro ⟨a, b, c⟩ (h | ⟨h1, h2⟩)
    · cases h
      simp only [moulin_majority_full_hash.hash.Stream.read_loop.body, if_pos (show 0#usize < Slice.len o by scalar_tac)]
      refine spec_bind (part o ho) ?_
      rintro ⟨c, t1, o'⟩ ⟨c1, c2⟩
      dsimp only at c1 c2
      step as ⟨d, hd⟩
      exact ⟨.inr ⟨by omega, c2⟩, by simp; omega⟩
    · have := length_of_first h2
      dsimp only at h1 this
      simp only [moulin_majority_full_hash.hash.Stream.read_loop.body, if_neg (show ¬ c < Slice.len b by scalar_tac), spec_ok]
      exact h2
  · rintro ⟨t1, o'⟩ h
    exact (spec_ok _).2 (by rw [o2, Array.from_slice_val _ _ (length_of_first h)]; exact h)
end Refine.MoulinMajorityFull.Keccak
