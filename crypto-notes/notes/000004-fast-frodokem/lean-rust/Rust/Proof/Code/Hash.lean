import Rust.Proof.Code.Bytes
import Rust.Proof.Code.Buf
import Rust.Proof.Code.Params
import Rust.Proof.Code.Sha3
import Rust.Proof.Code.Support
import Rust.Proof.Steps
import Rust.Proof.Math.Sponge

/-! The functions of frodo::hash meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

theorem rate_cases (set : ParamSet) : rate set = 136 ∨ rate set = 168 := by
  unfold rate; split <;> simp

omit [Unspecified] [Outside] [Contracts] in
theorem from_slice_val {α : Type} {n : Std.Usize} (a : Aeneas.Std.Array α n) (s : Aeneas.Std.Slice α)
    (h : s.val.length = n.val) : (Aeneas.Std.Array.from_slice a s).val = s.val := by
  simp [Aeneas.Std.Array.from_slice, h]

omit [Outside] [Contracts] in
theorem len_xor_block (s : Seq u64) (p : Seq u8) : Seq.len (xor_block s p) = 25 := Seq.len_new ..

omit [Outside] [Contracts] in
theorem group_zero (l : List Std.U64) (h : l.length = 50) : group (by64 l) 0 = by64 (l.take 25) := by
  rw [by64_take _ (by omega)]; rfl

omit [Outside] [Contracts] in
theorem group_one (l : List Std.U64) (h : l.length = 50) : group (by64 l) 1 = by64 (l.drop 25) := by
  rw [by64_drop _ (by omega), Seq.skip, len_by64, h]; rfl

/-- Closes the side conditions that are about lengths. -/
macro "side" : tactic => `(tactic| all_goals try (first | scalar_tac | (simp [*]; done) | (simp [*]; scalar_tac)))

omit [Outside] [Contracts] in
theorem absorb_short (s : Seq u64) (p : Seq u8) (r : Nat) (h : Seq.len p < r) : absorb_blocks s p r = s := by
  rw [absorb_blocks, ite_eq_left (.inr h)]

omit [Outside] [Contracts] in
theorem absorb_step (s : Seq u64) (p : Seq u8) (r : Nat) (h0 : 0 < r) (h : r ≤ Seq.len p) :
    absorb_blocks s p r = absorb_blocks (keccak_p (xor_block s (Seq.take p r))) (Seq.skip p r) r := by
  rw [absorb_blocks, ite_eq_right (by omega)]

omit [Outside] [Contracts] in
theorem iter_zero (s : Seq u64) : iter_p s 0 = s := by rw [iter_p]; simp

omit [Outside] [Contracts] in
theorem squeezed_zero (s : Seq u64) (r : Nat) : squeezed s r 0 = [] := rfl

omit [Outside] [Contracts] in
/-- One more block of output. -/
theorem squeezed_block (start : Seq u64) (r len k : Nat) (l w m : List Std.U8) (h0 : 0 < r) (hl : l.length = len)
    (h : k * r + r ≤ len) (hw : by8 w = state_bytes (iter_p start (k + 1)) r)
    (hm : m = l.take (k * r) ++ (w ++ (l.drop (k * r)).drop r))
    (old : ∀ t : Int, 0 ≤ t → t < (k * r : Nat) → Seq.index (by8 l) t = Seq.index (squeezed start r len) t) :
    m.length = len ∧ ∀ t : Int, 0 ≤ t → t < ((k + 1) * r : Nat) →
      Seq.index (by8 m) t = Seq.index (squeezed start r len) t := by
  have hn : w.length = r := by simpa [state_bytes, Seq.len_new] using congrArg Seq.len hw
  obtain ⟨w1, w2, w3⟩ := index_window l w m _ _ hn (by omega) hm
  refine ⟨by omega, fun t t0 t1 => ?_⟩
  rw [Nat.add_mul, Nat.one_mul] at t1
  by_cases ht : t < (k * r : Nat)
  · rw [w3 t t0 (by omega) (by omega), old t t0 ht]
  · have := lemma_squeezed_byte start r len k (t - (k * r : Nat)) (by omega) (by omega) (by push_cast at *; omega)
    rw [show (k : Int) * r + (t - (k * r : Nat)) = t by push_cast; omega,
      show (k : Int) + 1 = ((k + 1 : Nat) : Int) by push_cast; rfl, asNat_natCast] at this
    rw [w2 t (by omega) (by omega), hw, this, state_bytes, Seq.index_new _ _ (by omega) (by omega)]

omit [Outside] [Contracts] in
/-- The loops over whole blocks end at the last block. -/
theorem last_block (r len k : Nat) (hr : r = 136 ∨ r = 168) (h : mod (len : Int) r = 0) (h1 : k * r ≤ len)
    (h2 : len - k * r < r) : k * r = len ∧ asNat (div (len : Int) r) = k := by
  rcases hr with rfl | rfl <;> rw [mod_ne (by omega)] at h <;> rw [div_ne (by omega), asNat_of_nonneg (by omega)] <;> omega

@[step] theorem frodo.hash.blocks_in_spec (len : Std.Usize) (rate : Std.Usize)
    (h1 : rate.val = 136 ∨ rate.val = 168) :
    fastfrodo.frodo.hash.blocks_in len rate ⦃ r =>
      (r.val : Int) = div (len.val : Int) (rate.val : Int) ∧
      (r.val : Int) * (rate.val : Int) = (len.val : Int) - mod (len.val : Int) (rate.val : Int) ∧
      (len.val ≤ 65536 → r.val ≤ 1024) ⦄ := by
  unfold fastfrodo.frodo.hash.blocks_in
  simp only [global_simps]
  rcases h1 with h | h <;> step* <;> simp only [h, Verus.div, Verus.mod] <;> scalar_tac

@[step] theorem frodo.hash.whole_blocks_spec (set : fastfrodo.frodo.params.ParamSet) (data : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.frodo.hash.whole_blocks set data ⦃ r =>
      Seq.add (by8 r.1.val) (by8 r.2.val) = (by8 data.val) ∧
      mod (Seq.len (by8 r.1.val) : Int) (rate (vParamSet set) : Int) = 0 ∧
      (Seq.len (by8 r.2.val) : Int) = mod (Seq.len (by8 data.val) : Int) (rate (vParamSet set) : Int) ⦄ := by
  unfold fastfrodo.frodo.hash.whole_blocks
  have hr := rate_cases (vParamSet set)
  step as ⟨i1, i1_post⟩
  step
  have hm := (lemma_mod_range (data.len.val : Int) i1.val (by omega) (by omega))
  have hc : ((i2.val * i1.val : Nat) : Int) = i2.val * i1.val := by push_cast; rfl
  step*
  side
  rw [← by8_append, r_post2, r_post3, List.take_append_drop, ← r_post2, ← r_post3, ← i1_post]
  have : data.len.val = data.val.length := by simp
  simp only [len_by8, ← this, true_and]
  rw [show (r.1.val.length : Int) = data.len.val - mod (data.len.val : Int) i1.val by scalar_tac]
  refine ⟨hm.2.2.1, ?_⟩
  simp only [Aeneas.Std.Slice.length] at r_post1
  omega

@[step] theorem frodo.hash.add_block_loop_spec (RATE : Std.Usize) (s : Aeneas.Std.Slice Std.U64)
    (b : Aeneas.Std.Slice Std.U8) (h1 : RATE.val = 136 ∨ RATE.val = 168) (h2 : b.length = RATE.val) (h3 : s.length = 25) :
    fastfrodo.frodo.hash.add_block_loop RATE s b 0#usize ⦃ t => by64 t.val = xor_block (by64 s.val) (by8 b.val) ⦄ := by
  unfold fastfrodo.frodo.hash.add_block_loop
  apply loop.spec_decr_nat (measure := fun (_, l) => RATE.val / 8 - l.val)
    (inv := fun (t, l) => t.length = 25 ∧ l.val ≤ RATE.val / 8 ∧
      (∀ k : Int, 0 ≤ k ∧ k < l.val → Seq.index (by64 t.val) k = Seq.index (by64 s.val) k ^^^ le64_at (by8 b.val) (8 * k)) ∧
      ∀ k : Int, l.val ≤ k ∧ k < 25 → Seq.index (by64 t.val) k = Seq.index (by64 s.val) k)
    _ _ _ _ ⟨h3, by simp, by simp, by simp⟩
  rintro ⟨t, l⟩ ⟨j1, j2, j3, j4⟩
  unfold fastfrodo.frodo.hash.add_block_loop.body
  step*
  side
  · have hl : l.val < t.val.length := by scalar_tac
    have e : by64 s1.val = Seq.update (by64 t.val) l.val i4.bv := by simp [s1_post, by64_set]
    have e3 : i3.bv = Seq.index (by64 t.val) l.val := by rw [index_by64 _ _ hl, i3_post]
    refine ⟨by simp [*], by scalar_tac, fun k k0 k1 => ?_, fun k k0 k1 => ?_, by scalar_tac⟩
    · by_cases hk : k = l.val
      · subst hk
        rw [e, Seq.index_update_same _ _ k0 (by simpa using hl)]
        refine i4_post1.trans ?_
        rw [← j4 _ ⟨by omega, by scalar_tac⟩, ← e3, show 8 * (l.val : Int) = i1.val by omega, ← i2_post]
      · rw [e, Seq.index_update_ne _ _ hk, j3 k ⟨k0, by omega⟩]
    · rw [e, Seq.index_update_ne _ _ (by omega), j4 k ⟨by omega, k1⟩]
  · refine Seq.ext (by simp [len_xor_block, *]) fun k k0 k1 => ?_
    have k2 : k < 25 := by scalar_tac
    rw [xor_block, Seq.index_new LANES.toNat _ k0 k2]
    split
    · exact j3 k ⟨k0, by scalar_tac⟩
    · exact j4 k ⟨by scalar_tac, k2⟩

@[step] theorem frodo.hash.add_block_spec (RATE : Std.Usize) (s : Aeneas.Std.Slice Std.U64) (block : Aeneas.Std.Slice Std.U8)
    (h1 : RATE.val = 136 ∨ RATE.val = 168)
    (h2 : Seq.len (by8 block.val) = RATE.val)
    (h3 : Seq.len (by64 s.val) = 25) :
    fastfrodo.frodo.hash.add_block RATE s block ⦃ s' =>
      (by64 s'.val) = xor_block (by64 s.val) (by8 block.val) ⦄ := by
  unfold fastfrodo.frodo.hash.add_block
  simp only [len_by8, len_by64] at h2 h3
  step*
  have : b.val = block.val := by rw [b_post2, ← h2, List.take_length]
  simp_all

@[step] theorem frodo.hash.add_whole_block_spec (s : Aeneas.Std.Slice Std.U64) (block : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 block.val) = 136 ∨ Seq.len (by8 block.val) = 168)
    (h2 : Seq.len (by64 s.val) = 25) :
    fastfrodo.frodo.hash.add_whole_block s block ⦃ s' =>
      (by64 s'.val) = xor_block (by64 s.val) (by8 block.val) ⦄ := by
  unfold fastfrodo.frodo.hash.add_whole_block
  simp only [global_simps]
  step*
  all_goals scalar_tac

omit [Outside] [Contracts] in
theorem padded_block (x y z : Seq u8) (r : Nat) (h1 : r = 136 ∨ r = 168) (h2 : Seq.len x + Seq.len y + Seq.len z < r) :
    let b0 := Seq.take (Seq.new 168 fun _ => 0#8) r
    let b1 := Seq.add (Seq.add (Seq.take b0 (0 : Nat)) x) (Seq.skip b0 ((0 : Nat) + Seq.len x))
    let b2 := Seq.add (Seq.add (Seq.take b1 (Seq.len x)) y) (Seq.skip b1 (Seq.len x + Seq.len y))
    let b3 := Seq.add (Seq.add (Seq.take b2 (Seq.len x + Seq.len y : Nat)) z)
      (Seq.skip b2 ((Seq.len x + Seq.len y : Nat) + Seq.len z))
    let b4 := Seq.update b3 (Seq.len x + Seq.len y + Seq.len z : Nat) 0x1f#8
    Seq.update b4 (r - 1 : Nat) (Seq.index b4 (r - 1 : Nat) ||| 0x80#8) = pad (Seq.add (Seq.add x y) z) r SHAKE_PAD := by
  intro b0 b1 b2 b3 b4
  have f0 : Seq.len b0 = r ∧ ∀ i : Int, 0 ≤ i → i < r → Seq.index b0 i = 0#8 := by grind
  clear_value b0
  have f1 : Seq.len b1 = r ∧ (∀ i : Int, 0 ≤ i → i < Seq.len x → Seq.index b1 i = Seq.index x i) ∧
      ∀ i : Int, Seq.len x ≤ i → i < r → Seq.index b1 i = 0#8 := by grind
  clear_value b1
  have f2 : Seq.len b2 = r ∧ (∀ i : Int, 0 ≤ i → i < Seq.len x + Seq.len y → Seq.index b2 i = Seq.index (Seq.add x y) i) ∧
      ∀ i : Int, Seq.len x + Seq.len y ≤ i → i < r → Seq.index b2 i = 0#8 := by grind
  clear_value b2
  have lt : Seq.len (Seq.add (Seq.add x y) z) = Seq.len x + Seq.len y + Seq.len z := by grind
  have f3 : Seq.len b3 = r ∧ (∀ i : Int, 0 ≤ i → i < Seq.len (Seq.add (Seq.add x y) z) →
      Seq.index b3 i = Seq.index (Seq.add (Seq.add x y) z) i) ∧
      ∀ i : Int, Seq.len (Seq.add (Seq.add x y) z) ≤ i → i < r → Seq.index b3 i = 0#8 := by grind
  clear_value b3
  have p := lemma_pad_len (Seq.add (Seq.add x y) z) r (by omega)
  simp only [b4, ← lt]
  generalize Seq.add (Seq.add x y) z = t at *
  refine Seq.ext (by simp [Seq.len_update, f3.1, p.2]) fun i i0 i1 => ?_
  simp only [Seq.len_update, f3.1] at i1
  simp only [pad, p.1, SHAKE_PAD]
  grind

@[step] theorem frodo.hash.add_last_block_spec (s : Aeneas.Std.Array Std.U64 25#usize) (rate : Std.Usize) (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8) (z : Aeneas.Std.Slice Std.U8)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : Seq.len (by8 x.val) + Seq.len (by8 y.val) + Seq.len (by8 z.val) < rate.val) :
    fastfrodo.frodo.hash.add_last_block s rate x y z ⦃ s' =>
      (by64 s'.val) = xor_block (by64 s.val) (pad (Seq.add (Seq.add (by8 x.val) (by8 y.val)) (by8 z.val)) rate.val SHAKE_PAD) ⦄ := by
  unfold fastfrodo.frodo.hash.add_last_block
  simp only [global_simps]
  step*
  side
  have l3 := congrArg Seq.len s3_post
  rw [len_xor_block, len_by64] at l3
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simpa using l3), s3_post, s2_post]
  congr 1
  have e0 : by8 block.val = Seq.take (Seq.new 168 fun _ => 0#8) rate.val := by
    rw [block_post2, s1_post, by8_take _ (by scalar_tac), buffer_post]
  have l4 : i8.val < block4.val.length := by simp [*]; scalar_tac
  have e4 : by8 block4.val = Seq.update (by8 block3.val) len.val 0x1f#8 := by simp [block4_post, by8_set]
  have e9 : i9.bv = Seq.index (by8 block4.val) i8.val := by rw [index_by8 _ _ l4, i9_post]
  have e5 : by8 block5.val = Seq.update (by8 block4.val) i8.val (i9.bv ||| 0x80#8) := by
    simp [block5_post, by8_set, i10_post1]
  have hx : x.len.val = Seq.len (by8 x.val) := by simp
  have hy : y.len.val = Seq.len (by8 y.val) := by simp
  have hz : z.len.val = Seq.len (by8 z.val) := by simp
  rw [e5, e9, e4, block3_post1, block2_post1, block1_post1, e0, i8_post, len_post, i2_post, i7_post, hx, hy, hz]
  exact padded_block _ _ _ _ h1 h2

@[step] theorem frodo.hash.finish_spec (perm : fastfrodo.sha3.Perm) (set : fastfrodo.frodo.params.ParamSet) (s : Aeneas.Std.Array Std.U64 25#usize) (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8) (z : Aeneas.Std.Slice Std.U8) (out : Aeneas.Std.Slice Std.U8) (front : Seq u8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : mod (Seq.len front : Int) (rate (vParamSet set) : Int) = 0)
    (h2 : (by64 s.val) = absorb_blocks zero_lanes front (rate (vParamSet set)))
    (h3 : Seq.len (by8 x.val) + Seq.len (by8 y.val) + Seq.len (by8 z.val) < rate (vParamSet set))
    (h4 : Seq.len (by8 out.val) % 8 = 0)
    (h5 : Seq.len (by8 out.val) ≤ 136) :
    fastfrodo.frodo.hash.finish perm set s x y z out ⦃ s' out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = shake (params (vParamSet set)) (Seq.add (Seq.add (Seq.add front (by8 x.val)) (by8 y.val)) (by8 z.val)) (8 * Seq.len (by8 out.val)) ⦄ := by
  unfold fastfrodo.frodo.hash.finish
  have hr := rate_cases (vParamSet set)
  step*
  have h6 := lemma_last_block front (Seq.add (Seq.add (by8 x.val) (by8 y.val)) (by8 z.val)) (rate (vParamSet set))
    (by simp only [Seq.len_add]; omega) h1
  refine ⟨by rw [out1_post, state_bytes, Seq.len_new], ?_⟩
  rw [(lemma_shake ..).1, sponge, squeeze, ite_eq_left (by omega), out1_post, Nat.mul_div_cancel_left _ (by decide)]
  congr 1
  rw [s3_post, Aeneas.Std.Array.val_to_slice, s2_post, s1_post, h2, i_post, ← h6, finalized]
  simp only [Seq.add, List.append_assoc]

@[step] theorem frodo.hash.absorb_at_spec (RATE : Std.Usize) (perm : fastfrodo.sha3.Perm) (s : Aeneas.Std.Array Std.U64 25#usize) (data : Aeneas.Std.Slice Std.U8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : RATE.val = 136 ∨ RATE.val = 168) :
    fastfrodo.frodo.hash.absorb_at RATE perm s data ⦃ s' =>
      (by64 s'.val) = absorb_blocks (by64 s.val) (by8 data.val) RATE.val ⦄ := by
  unfold fastfrodo.frodo.hash.absorb_at fastfrodo.frodo.hash.absorb_at_loop
  apply loop.spec_decr_nat (measure := fun (_, rest) => rest.length)
    (inv := fun (t, rest) => absorb_blocks (by64 t.val) (by8 rest.val) RATE.val =
      absorb_blocks (by64 s.val) (by8 data.val) RATE.val) _ _ _ _ rfl
  rintro ⟨t, rest⟩ hi
  simp only at hi
  unfold fastfrodo.frodo.hash.absorb_at_loop.body
  step*
  side
  · have l2 := congrArg Seq.len s2_post
    rw [len_xor_block, len_by64] at l2
    refine ⟨?_, by scalar_tac⟩
    rw [← hi, absorb_step _ (by8 rest.val) _ (by omega) (by scalar_tac), s4_post, to_slice_mut_back_post,
      from_slice_val _ _ (by simpa using l2), s2_post, s1_post, block_post2, block_post3,
      by8_take _ (by scalar_tac), by8_drop _ (by scalar_tac)]
  · rw [← hi, absorb_short _ _ _ (by scalar_tac)]

omit [Unspecified] [Outside] [Contracts] in
theorem copy_if (c : Std.Usize) (x a : Aeneas.Std.Slice Std.U64) (h : c.val ≠ 0 → x.length = a.length) :
    (if (c != 0#usize) = true then core.slice.Slice.copy_from_slice core.marker.CopyU64 x a else ok x) ⦃ y =>
      y.length = x.length ∧ (c.val ≠ 0 → y = a) ⦄ := by
  split
  · step*
    all_goals scalar_tac
  · simp only [WP.spec_ok, true_and]
    intro; scalar_tac

@[step] theorem frodo.hash.both_spec (runs : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Sponge2) (a : Aeneas.Std.Slice Std.U64) (input : Aeneas.Std.Slice Std.U8) (rate_in : Std.Usize) (b : Aeneas.Std.Slice Std.U64) (out : Aeneas.Std.Slice Std.U8) (rate_out : Std.Usize) (blocks : Std.Usize)
    (hc1 : Chosen.sponge2)
    (h1 : blocks.val ≤ 1024)
    (h2 : rate_in.val = 0 ∨ rate_in.val = 136 ∨ rate_in.val = 168)
    (h3 : rate_out.val = 0 ∨ rate_out.val = 136 ∨ rate_out.val = 168)
    (h4 : (Seq.len (by8 input.val) : Int) = (blocks.val : Int) * (rate_in.val : Int))
    (h5 : (Seq.len (by8 out.val) : Int) = (blocks.val : Int) * (rate_out.val : Int))
    (h6 : Seq.len (by64 a.val) = (if rate_in.val = 0 then 0 else 25 : Nat))
    (h7 : Seq.len (by64 b.val) = (if rate_out.val = 0 then 0 else 25 : Nat)) :
    fastfrodo.frodo.hash.both runs a input rate_in b out rate_out blocks ⦃ a' b' out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (rate_in.val ≠ 0 → (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) rate_in.val) ∧
      (rate_out.val ≠ 0 → (by8 out'.val) = squeezed (by64 b.val) rate_out.val (Seq.len (by8 out.val))) ∧
      (rate_out.val ≠ 0 → (by64 b'.val) = iter_p (by64 b.val) blocks.val) ∧
      a'.val.length = a.val.length ∧ b'.val.length = b.val.length ⦄ := by
  unfold fastfrodo.frodo.hash.both
  split
  · rename_i hb
    have hb : blocks.val = 0 := by scalar_tac
    simp only [hb, Nat.cast_zero, Int.zero_mul, Nat.cast_eq_zero] at h4 h5
    simp only [WP.spec_ok, WP.uncurry'_pair, hb, iter_zero, h5, squeezed_zero, true_and, implies_true, and_true]
    exact ⟨fun h => (absorb_short _ _ _ (by omega)).symm, fun _ => List.eq_nil_of_length_eq_zero h5⟩
  simp only [len_by64] at h6 h7
  replace h6 : rate_in.val ≠ 0 → a.val.length = 25 := fun h => by simpa [h] using h6
  replace h7 : rate_out.val ≠ 0 → b.val.length = 25 := fun h => by simpa [h] using h7
  step
  step
  step
  side
  have ls : s.val.length = 50 := by simp [*]
  apply WP.spec_bind (copy_if rate_in x a fun h => by have := h6 h; scalar_tac)
  rintro x1 ⟨lx, ex⟩
  apply WP.spec_bind (copy_if rate_out y b fun h => by have := h7 h; scalar_tac)
  rintro y1 ⟨ly, ey⟩
  obtain ⟨e1, l1⟩ := x_post4 x1 y1 (by scalar_tac) (by scalar_tac)
  have e2 : (to_slice_mut_back (split_at_mut_back (x1, y1))).val = x1.val ++ y1.val := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by scalar_tac), e1]
  have g0 : group (by64 (x1.val ++ y1.val)) 0 = by64 x1.val := by
    rw [group_zero _ (by simp; scalar_tac), List.take_left' (by scalar_tac)]
  have g1 : group (by64 (x1.val ++ y1.val)) 1 = by64 y1.val := by
    rw [group_one _ (by simp; scalar_tac), List.drop_left' (by scalar_tac)]
  step as ⟨a2, out1, k⟩
  · simp only [sponge2.requires, usz_toNat]
    exact ⟨⟨by scalar_tac, h1⟩, h2, h3, h4, h5⟩
  simp only [sponge2.ensures, usz_toNat, e2, g0, g1] at k
  obtain ⟨k1, k2, k3, k4⟩ := k
  step
  step
  side
  have l2 : s2.val = a2.val := by simp [*]
  rw [group_zero _ (by simp), ← l2, ← x2_post2] at k2
  rw [group_one _ (by simp), ← l2, ← x2_post3] at k4
  have l3 : s2.val.length = 50 := by simp [l2]
  apply WP.spec_bind (copy_if rate_in a x2 fun h => by have := h6 h; scalar_tac)
  rintro a3 ⟨la, ea⟩
  have fa : rate_in.val ≠ 0 → by64 a3.val = absorb_blocks (by64 a.val) (by8 input.val) rate_in.val := fun h => by
    rw [ea h, k2 h, ex h]
  split
  · have h : rate_out.val ≠ 0 := by scalar_tac
    have := h7 h
    step
    exact ⟨k1, fa, fun h => by rw [← ey h]; exact k3 h, fun h => by rw [← ey h, ← k4, b1_post], la, by scalar_tac⟩
  · have h : rate_out.val = 0 := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1, fa, fun g => absurd h g, fun g => absurd h g, la, trivial⟩

@[step] theorem frodo.hash.Engine.sponge2_spec (self : fastfrodo.frodo.hash.Engine)
    (hc1 : Engine.chosen self) :
    fastfrodo.frodo.hash.Engine.sponge2 self ⦃ r =>
      (r.isSome = true → Chosen.sponge2) ⦄ := by
  unfold fastfrodo.frodo.hash.Engine.sponge2
  obtain ⟨h, -⟩ := hc1
  split <;> rename_i e <;> simp only [WP.spec_ok]
  · rename_i p _
    cases p with
    | none => simp
    | some u => exact fun _ => ⟨_, _, _, _, h.symm.trans e⟩
  · simp

@[step] theorem frodo.hash.absorb_spec (engine : fastfrodo.frodo.hash.Engine) (s : Aeneas.Std.Array Std.U64 25#usize) (rate : Std.Usize) (data : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (Seq.len (by8 data.val) : Int) (rate.val : Int) = 0)
    (h3 : Seq.len (by8 data.val) ≤ 65536) :
    fastfrodo.frodo.hash.absorb engine s rate data ⦃ s' =>
      (by64 s'.val) = absorb_blocks (by64 s.val) (by8 data.val) rate.val ⦄ := by
  unfold fastfrodo.frodo.hash.absorb
  simp only [global_simps]
  have hp := hc1.2
  step*
  side
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp [*]), s4_post1 (by omega), s1_post]

@[step] theorem frodo.hash.resume_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (s : Aeneas.Std.Array Std.U64 25#usize) (done_ : Std.Usize) (data : Aeneas.Std.Slice Std.U8) (tail : Aeneas.Std.Slice Std.U8) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : done_.val ≤ Seq.len (by8 data.val) ∧ Seq.len (by8 data.val) ≤ 65536)
    (h2 : mod (done_.val : Int) (rate (vParamSet set) : Int) = 0)
    (h3 : (by64 s.val) = absorb_blocks zero_lanes (Seq.take (by8 data.val) (done_.val : Int)) (rate (vParamSet set)))
    (h4 : mod (Seq.len (by8 data.val) : Int) (rate (vParamSet set) : Int) + (Seq.len (by8 tail.val) : Int) < (rate (vParamSet set) : Int))
    (h5 : Seq.len (by8 out.val) % 8 = 0)
    (h6 : Seq.len (by8 out.val) ≤ 136) :
    fastfrodo.frodo.hash.resume engine set s done_ data tail out ⦃ s' out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = shake (params (vParamSet set)) (Seq.add (by8 data.val) (by8 tail.val)) (8 * Seq.len (by8 out.val)) ⦄ := by
  unfold fastfrodo.frodo.hash.resume
  have hp := hc1.2
  have hr := rate_cases (vParamSet set)
  step
  have f1 := lemma_whole_before done_.val (Seq.len (by8 data.val)) (rate (vParamSet set)) (by omega) (by omega) h2
  have f2 := lemma_whole_difference _ done_.val (rate (vParamSet set)) (by omega) front_post1 h2
  have f3 := congrArg Seq.len front_post
  rw [Seq.len_add] at f3
  step
  side
  step
  have e : by8 left.val = Seq.skip (by8 front.val) done_.val := by
    rw [← by8_drop _ (by scalar_tac)]; simp [*]
  have le : (Seq.len (by8 left.val) : Int) = Seq.len (by8 front.val) - done_.val := by scalar_tac
  step
  step
  have e2 : Seq.add (Seq.take (by8 data.val) done_.val) (by8 left.val) = by8 front.val := by
    rw [e, ← front_post]; apply Seq.ext <;> grind
  have f4 := lemma_absorb_blocks_append zero_lanes (Seq.take (by8 data.val) done_.val) (by8 left.val) (rate (vParamSet set))
    (by omega) (by rw [show (Seq.len (Seq.take (by8 data.val) done_.val) : Int) = done_.val by grind]; exact h2)
  step with frodo.hash.finish_spec (front := by8 front.val)
  refine ⟨s'_post, ?_⟩
  rw [s'_post1, front_post, none1_post]
  simp [by8, Seq.add, Aeneas.Std.Array.empty]

@[step] theorem frodo.hash.Engine.new_spec (form : fastfrodo.kernels.frodo.Form)
    (hc1 : form = Outside.form) :
    fastfrodo.frodo.hash.Engine.new form ⦃ r =>
      r.form = form ∧
      Engine.chosen r ⦄ := by
  unfold fastfrodo.frodo.hash.Engine.new
  step*
  exact ⟨hc1, p_post⟩

@[step] theorem frodo.hash.short_spec (perm : fastfrodo.sha3.Perm) (set : fastfrodo.frodo.params.ParamSet) (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8) (z : Aeneas.Std.Slice Std.U8) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : Seq.len (by8 x.val) + Seq.len (by8 y.val) + Seq.len (by8 z.val) < rate (vParamSet set))
    (h2 : Seq.len (by8 out.val) % 8 = 0)
    (h3 : Seq.len (by8 out.val) ≤ 136) :
    fastfrodo.frodo.hash.short perm set x y z out ⦃ out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = shake (params (vParamSet set)) (Seq.add (Seq.add (by8 x.val) (by8 y.val)) (by8 z.val)) (8 * Seq.len (by8 out.val)) ⦄ := by
  unfold fastfrodo.frodo.hash.short
  have hr := rate_cases (vParamSet set)
  step
  step with frodo.hash.finish_spec (front := [])
  · rw [mod_ne (by omega)]; rfl
  · rw [absorb_short _ _ _ (by simp only [Seq.len_nil]; omega)]; simp [*]
  · exact ⟨__post, __post1⟩

@[step] theorem frodo.hash.store_whole_block_spec (s : Aeneas.Std.Slice Std.U64) (block : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 block.val) = 136 ∨ Seq.len (by8 block.val) = 168)
    (h2 : Seq.len (by64 s.val) = 25) :
    fastfrodo.frodo.hash.store_whole_block s block ⦃ block' =>
      (by8 block'.val) = state_bytes (by64 s.val) (Seq.len (by8 block.val)) ⦄ := by
  unfold fastfrodo.frodo.hash.store_whole_block
  simp only [global_simps]
  step*
  all_goals scalar_tac

theorem frodo.hash.batched_at_loop_spec (perm : fastfrodo.sha3.Perm) (rate : Std.Usize)
    (input out : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 50#usize)
    (hc1 : perm = .Kernel Outside.permutation) (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (input.val.length : Int) (rate.val : Int) = 0) (h3 : out.val.length = input.val.length) :
    fastfrodo.frodo.hash.batched_at_loop perm rate input out a 0#usize ⦃ out' a' =>
      group (by64 a'.val) 0 = absorb_blocks (group (by64 a.val) 0) (by8 input.val) rate.val ∧
      out'.val.length = out.val.length ∧
      by8 out'.val = squeezed (group (by64 a.val) 1) rate.val out.val.length ∧
      group (by64 a'.val) 1 = iter_p (group (by64 a.val) 1) (asNat (div (out.val.length : Int) (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.batched_at_loop
  apply loop.spec_decr_nat (measure := fun (_, _, p) => input.length - p.val)
    (inv := fun (o, t, p) => ∃ k : Nat, o.val.length = out.val.length ∧ p.val = k * rate.val ∧ p.val ≤ out.val.length ∧
      group (by64 t.val) 1 = iter_p (group (by64 a.val) 1) k ∧
      absorb_blocks (group (by64 t.val) 0) (by8 (input.val.drop p.val)) rate.val =
        absorb_blocks (group (by64 a.val) 0) (by8 input.val) rate.val ∧
      ∀ j : Int, 0 ≤ j → j < (k * rate.val : Nat) →
        Seq.index (by8 o.val) j = Seq.index (squeezed (group (by64 a.val) 1) rate.val out.val.length) j)
    _ _ _ _ ⟨0, rfl, by simp, by simp, (iter_zero _).symm, by simp, by simp; omega⟩
  rintro ⟨o, t, p⟩ ⟨k, j1, j2, j3, j4, j5, j6⟩
  unfold fastfrodo.frodo.hash.batched_at_loop.body
  step*
  side
  · have lx := congrArg Seq.len x1_post
    rw [len_xor_block, len_by64] at lx
    have ls : s.val.length = 50 := by simp [*]
    obtain ⟨c1, c2⟩ := x_post4 x1 s1 (by scalar_tac) x_post1
    have c3 : (to_slice_mut_back (split_at_mut_back (x1, s1))).val = x1.val ++ s1.val := by
      rw [to_slice_mut_back_post, from_slice_val _ _ (by scalar_tac), c1]
    rw [c3, group_zero (x1.val ++ s1.val) (by simp; scalar_tac), List.take_left' lx, x1_post, x_post2, s_post,
      ← group_zero _ (by simp)] at a2_post
    rw [c3, group_one (x1.val ++ s1.val) (by simp; scalar_tac), List.drop_left' lx, x_post3, s_post,
      ← group_one _ (by simp), j4, ← (lemma_iter_p_step _ _).2] at a2_post1
    have lb := congrArg Seq.len block4_post
    simp only [state_bytes, Seq.len_new, len_by8] at lb
    obtain ⟨e1, l1⟩ := block3_post4 block4 s5 (by scalar_tac) block3_post1
    obtain ⟨e2, l2⟩ := s4_post4 s4 _ s4_post (l1.trans s4_post1)
    rw [e1, s4_post2, block3_post3, s4_post3, j2] at e2
    have ey : by64 y.val = group (by64 a2.val) 1 := by rw [group_one _ (by simp)]; simp [*]
    obtain ⟨w1, w2⟩ := squeezed_block (group (by64 a.val) 1) rate.val _ k _ _ _ (by omega) j1 (by scalar_tac)
      (by rw [block4_post, ey, a2_post1]; congr 1; scalar_tac) e2 j6
    refine ⟨⟨k + 1, w1, by rw [Nat.add_mul]; omega, by scalar_tac, a2_post1, ?_, w2⟩, by scalar_tac⟩
    have eb : block.val = input.val.drop p.val := by simp [*]
    rw [← j5, absorb_step _ (by8 (input.val.drop p.val)) _ (by omega) (by simp; scalar_tac), a2_post, at1_post,
      ← List.drop_drop, by8_drop _ (by simp; scalar_tac), ← by8_take _ (by simp; scalar_tac), ← eb]
    simp only [*]
  · obtain ⟨f1, f2⟩ := last_block rate.val out.val.length k h1 (by rw [h3]; exact h2) (by omega) (by scalar_tac)
    refine ⟨?_, j1, Seq.ext (by simp [lemma_squeezed_len, j1]) fun j a b => j6 j a (by scalar_tac), by rw [f2, j4]⟩
    rw [← j5, absorb_short _ _ _ (by simp; scalar_tac)]

@[step] theorem frodo.hash.batched_at_spec (perm : fastfrodo.sha3.Perm) (rate : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (Seq.len (by8 input.val) : Int) (rate.val : Int) = 0)
    (h3 : Seq.len (by8 out.val) = Seq.len (by8 input.val)) :
    fastfrodo.frodo.hash.batched_at perm rate a input b out ⦃ a' b' out' =>
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) rate.val ∧
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = squeezed (by64 b.val) rate.val (Seq.len (by8 out.val)) ∧
      (by64 b'.val) = iter_p (by64 b.val) (asNat (div (Seq.len (by8 out.val) : Int) (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.batched_at
  simp only [len_by8] at *
  step
  step
  step
  step
  side
  step
  step
  side
  step
  step
  side
  obtain ⟨e1, l1⟩ := x_post4 s1 s2 (by simp [*]) (by simp [*])
  have e2 : (to_slice_mut_back (split_at_mut_back (s1, s2))).val = a.val ++ b.val := by
    rw [to_slice_mut_back_post, from_slice_val _ _ (by simpa [s_post] using l1), e1]; simp [*]
  have f := frodo.hash.batched_at_loop_spec perm rate input out (to_slice_mut_back (split_at_mut_back (s1, s2))) hc1 h1 h2 h3
  rw [e2, group_zero (a.val ++ b.val) (by simp), group_one (a.val ++ b.val) (by simp), List.take_left' (by simp),
    List.drop_left' (by simp)] at f
  simp only [x1_post, y1_post]
  apply WP.spec_bind f
  rintro ⟨out1, a2⟩ ⟨f1, f2, f3, f4⟩
  step*
  side
  rw [group_zero _ (by simp)] at f1
  rw [group_one _ (by simp)] at f4
  rw [to_slice_mut_back1_post, to_slice_mut_back2_post, from_slice_val _ _ (by simp [*]), from_slice_val _ _ (by simp [*])]
  refine ⟨?_, f2, f3, ?_⟩
  · rw [← f1]; simp [*]
  · rw [← f4]; simp [*]

@[step] theorem frodo.hash.batched_spec (perm : fastfrodo.sha3.Perm) (rate : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (Seq.len (by8 input.val) : Int) (rate.val : Int) = 0)
    (h3 : Seq.len (by8 out.val) = Seq.len (by8 input.val)) :
    fastfrodo.frodo.hash.batched perm rate a input b out ⦃ a' b' out' =>
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) rate.val ∧
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = squeezed (by64 b.val) rate.val (Seq.len (by8 out.val)) ∧
      (by64 b'.val) = iter_p (by64 b.val) (asNat (div (Seq.len (by8 out.val) : Int) (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.batched
  simp only [global_simps]
  step*
  all_goals simp_all

@[step] theorem frodo.hash.squeeze_at_spec (RATE : Std.Usize) (perm : fastfrodo.sha3.Perm) (s : Aeneas.Std.Array Std.U64 25#usize) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : perm = .Kernel Outside.permutation)
    (h1 : RATE.val = 136 ∨ RATE.val = 168)
    (h2 : mod (Seq.len (by8 out.val) : Int) (RATE.val : Int) = 0) :
    fastfrodo.frodo.hash.squeeze_at RATE perm s out ⦃ s' out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = squeezed (by64 s.val) RATE.val (Seq.len (by8 out.val)) ∧
      (by64 s'.val) = iter_p (by64 s.val) (asNat (div (Seq.len (by8 out.val) : Int) (RATE.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.squeeze_at fastfrodo.frodo.hash.squeeze_at_loop
  simp only [len_by8] at *
  apply loop.spec_decr_nat (measure := fun (_, _, a) => out.length - a.val)
    (inv := fun (t, o, a) => ∃ k : Nat, o.val.length = out.val.length ∧ a.val = k * RATE.val ∧ a.val ≤ out.val.length ∧
      by64 t.val = iter_p (by64 s.val) k ∧ ∀ j : Int, 0 ≤ j → j < (k * RATE.val : Nat) →
        Seq.index (by8 o.val) j = Seq.index (squeezed (by64 s.val) RATE.val out.val.length) j)
    _ _ _ _ ⟨0, rfl, by simp, by simp, (iter_zero _).symm, by simp; omega⟩
  rintro ⟨t, o, a⟩ ⟨k, j1, j2, j3, j4, j5⟩
  unfold fastfrodo.frodo.hash.squeeze_at_loop.body
  step*
  side
  · have lb := congrArg Seq.len block1_post
    simp only [state_bytes, Seq.len_new, len_by8] at lb
    obtain ⟨e1, l1⟩ := block_post4 block1 s3 (by scalar_tac) block_post1
    obtain ⟨e2, l2⟩ := s2_post4 s2 _ s2_post (l1.trans s2_post1)
    rw [e1, s2_post2, block_post3, s2_post3, j2] at e2
    have es : by64 s1.val = iter_p (by64 s.val) (k + 1) := by rw [s1_post, j4, (lemma_iter_p_step _ _).2]
    obtain ⟨w1, w2⟩ := squeezed_block (by64 s.val) RATE.val _ k _ _ _ (by omega) j1 (by scalar_tac)
      (by rw [block1_post, s4_post, Aeneas.Std.Array.val_to_slice, es]; congr 1; scalar_tac) e2 j5
    exact ⟨⟨k + 1, w1, by rw [Nat.add_mul]; omega, by scalar_tac, es, w2⟩, by scalar_tac⟩
  · obtain ⟨f1, f2⟩ := last_block RATE.val out.val.length k h1 h2 (by omega) (by scalar_tac)
    refine ⟨j1, Seq.ext (by simp [lemma_squeezed_len, j1]) fun j a b => j5 j a (by scalar_tac), by rw [f2, j4]⟩

@[step] theorem frodo.hash.squeeze_spec (engine : fastfrodo.frodo.hash.Engine) (s : Aeneas.Std.Array Std.U64 25#usize) (rate : Std.Usize) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (Seq.len (by8 out.val) : Int) (rate.val : Int) = 0)
    (h3 : Seq.len (by8 out.val) ≤ 65536) :
    fastfrodo.frodo.hash.squeeze engine s rate out ⦃ s' out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = squeezed (by64 s.val) rate.val (Seq.len (by8 out.val)) ∧
      (by64 s'.val) = iter_p (by64 s.val) (asNat (div (Seq.len (by8 out.val) : Int) (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.squeeze
  simp only [global_simps]
  have hp := hc1.2
  step*
  side
  refine ⟨__post, by rw [← s3_post]; exact __post2 (by omega), ?_⟩
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp [*]), __post3 (by omega), s3_post, len_by8,
    show (out.val.length : Int) = out.len.val by simp, ← blocks_post, asNat_natCast]

@[step] theorem frodo.hash.absorb_and_squeeze_spec (engine : fastfrodo.frodo.hash.Engine) (rate : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (out : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : mod (Seq.len (by8 input.val) : Int) (rate.val : Int) = 0)
    (h3 : Seq.len (by8 input.val) ≤ 65536)
    (h4 : Seq.len (by8 out.val) = Seq.len (by8 input.val)) :
    fastfrodo.frodo.hash.absorb_and_squeeze engine rate a input b out ⦃ a' b' out' =>
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) rate.val ∧
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = squeezed (by64 b.val) rate.val (Seq.len (by8 out.val)) ∧
      (by64 b'.val) = iter_p (by64 b.val) (asNat (div (Seq.len (by8 out.val) : Int) (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.hash.absorb_and_squeeze
  have hp := hc1.2
  step*
  side
  · have h0 : Seq.len (by8 input.val) = 0 := by scalar_tac
    rw [h0] at h4
    rw [absorb_short _ _ _ (by omega), h4, div_ne (by omega)]
    exact ⟨rfl, List.eq_nil_of_length_eq_zero h4, by simp [asNat, iter_zero]⟩
  · rename_i e _ _
    subst_vars
    exact ⟨_, _, _, _, hc1.1.symm.trans (by assumption)⟩
  · refine ⟨?_, s2_post, by rw [← s1_post]; exact s2_post2 (by omega), ?_⟩
    · rw [to_slice_mut_back_post, from_slice_val _ _ (by simp [*]), s2_post1 (by omega), s_post]
    · rw [to_slice_mut_back1_post, from_slice_val _ _ (by simp [*]), s2_post3 (by omega), s1_post, h4, len_by8,
        show (input.val.length : Int) = input.len.val by simp, ← i1_post, asNat_natCast]

@[step] theorem frodo.hash.start_stream_spec (set : fastfrodo.frodo.params.ParamSet) (s : Aeneas.Std.Array Std.U64 25#usize) (domain : Std.U8) (seed : Aeneas.Std.Slice Std.U8)
    (h1 : (by64 s.val) = zero_lanes)
    (h2 : Seq.len (by8 seed.val) ≤ 64) :
    fastfrodo.frodo.hash.start_stream set s domain seed ⦃ s' =>
      (∀ (len : Nat), squeezed (by64 s'.val) (rate (vParamSet set)) len = shake (params (vParamSet set)) (Seq.add (Seq.push (Seq.empty : Seq u8) domain.bv) (by8 seed.val)) (8 * len)) ⦄ := by
  unfold fastfrodo.frodo.hash.start_stream
  have hr := rate_cases (vParamSet set)
  step*
  side
  rename_i len
  have e : Seq.add (Seq.add (by8 first.val) (by8 seed.val)) (by8 none1.val) =
      Seq.add (Seq.push (Seq.empty : Seq u8) domain.bv) (by8 seed.val) := by
    simp [first_post, none1_post, by8, Seq.add, Seq.push, Seq.empty, Aeneas.Std.Array.make, Aeneas.Std.Array.empty]
  have f := lemma_last_block [] (Seq.add (Seq.push (Seq.empty : Seq u8) domain.bv) (by8 seed.val)) (rate (vParamSet set))
    (by simp only [Seq.len_add, Seq.len_push, Seq.len_empty]; omega) (by rw [mod_ne (by omega)]; rfl)
  rw [absorb_short _ _ _ (by simp only [Seq.len_nil]; omega)] at f
  rw [lemma_squeezed _ _ _ (by omega), (lemma_shake ..).1, sponge, Nat.mul_div_cancel_left _ (by decide), s'_post, e, h1,
    i_post, ← f]
  rfl

end FrodoAsm.Verus.Kem
