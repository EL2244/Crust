import FaestRefine.Proof.BasicParams
import FaestRefine.Proof.BasicMatrix
/-! The models of tf-core as steps, and the codecs of hash.rs. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits

@[step] theorem one_spec : gf128.Gf128.ONE ⦃ y => y = 1 ⦄ := by simp [gf128.Gf128.ONE]
@[step] theorem mul_spec (x y : K) : gf128.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul x y ⦃ z => z = x * y ⦄ := by
  simp [gf128.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul]
@[step] theorem dot_spec {N : Usize} (a b : Std.Array K N) :
    gf128.Gf128.dot a b ⦃ z => z = (List.zipWith (· * ·) a.val b.val).sum ⦄ := by simp [gf128.Gf128.dot]
@[step] theorem times_bit_spec (x : K) (b : Bool) : gf128.Gf128.times_bit x b ⦃ z => z = if b then x else 0 ⦄ := by
  simp [gf128.Gf128.times_bit]

namespace Basic
theorem new_spec : shake.Shake.new 168#usize ⦃ s => s.input = [] ⦄ := by simp [shake.Shake.new]
theorem absorb_spec (s : shake.Shake 168#usize) (b : Slice U8) :
    s.absorb b ⦃ s' back => s'.input = s.input ++ bits b.val ∧ back = id ⦄ := by simp [shake.Shake.absorb]
theorem enc_output (N : Nat) (x : Bits) (d : U8) (tag : Tag) (h : d.val = domain tag) :
    Enc (output (x ++ bits [d]) 0 N) (xof tag x (8 * N)) := by
  have e : bits [d] = toBits (BitVec.ofNat 8 (domain tag)) := by simp [bits_cons, ← h]
  rw [Enc, bits_output _ (d := 8 * N) (by omega), xof, TfCore.toBits_ofBits (by rw [length_shake128]), e]; rfl
theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    v.extend_from_slice core.clone.CloneU8 s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  rw [alloc.vec.Vec.extend_from_slice, dif_pos h]
  split <;> rename_i e' <;> simp [e] at e'
  simp [e']
/-- Zero bytes after a string do not change what is read from it. -/
theorem ofBits_padded (n : Nat) (l : List U8) (k : Nat) : ofBits n (bits (l ++ .replicate k 0#u8)) = ofBits n (bits l) :=
  ofBits_congr fun i _ => by
    rw [getD_bits, getD_bits]
    by_cases h : i / 8 < l.length
    · simp [h, List.getElem?_append_left]
    · simp [h, List.getElem?_append_right (Nat.le_of_not_lt _), List.getElem?_replicate]
      split <;> simp [Byte.testBit]
end Basic
attribute [local step] Basic.extend_spec

@[step] theorem finish_spec (N : Usize) (s : shake.Shake 168#usize) (d : U8) :
    hash.finish N s d ⦃ (a : Bytes N) _ => ∀ tag, d.val = domain tag → Enc a.val (xof tag s.input (8 * N.val)) ⦄ := by
  simpa [hash.finish, shake.Shake.absorb, shake.Shake.finish, shake.Xof.bytes, lift] using Basic.enc_output _ _ d
@[step] theorem array_spec (N : Usize) (b : Slice U8) (start : Usize) (h : start.val + N.val ≤ b.length) :
    hash.array N b start ⦃ a => a.val = (b.val.drop start.val).take N.val ⦄ := by
  unfold hash.array; step*
  · scalar_tac
  · subst_vars
    rw [Array.from_slice_val _ _ (by scalar_tac)]
    simp [*, List.slice]
@[step] theorem decode_spec (N : Usize) (b : Slice U8) (h : 16 * N.val ≤ b.length + 16) :
    hash.decode N b ⦃ a => a.val = tab N.val fun i => ⟨ofBits 128 ((bits b.val).drop (128 * i))⟩ ⦄ := by
  unfold hash.decode hash.decode_loop; step*
  refine spec_mono (fill_loop _ (fun i x => x = ⟨ofBits 128 ((bits b.val).drop (128 * i))⟩) _ _ _ (by simp) le_rfl ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [hash.decode_loop.body, e]; step*
    · scalar_tac
    · have e1 : s1.val = (b.val.drop (16 * i.val)).take 16 := by
        rw [s1_post, List.slice, i2_post, List.take_eq_take_iff]; simp; scalar_tac
      have e2 : (index_mut_back s2).val = s1.val ++ .replicate (16 - s1.length) 0#u8 := by
        simp [s_post2, s2_post, List.setSlice!, -List.reduceReplicate, show s1.val.length ≤ 16 by scalar_tac]
      rw [a_post, g_post, e2, Basic.ofBits_padded, e1, bits_take, TfCore.ofBits_take _ le_rfl, bits_drop, ← Nat.mul_assoc]
  · intro it it' x e
    simp [hash.decode_loop.body, e]
  · rintro a ⟨ha, -⟩
    refine List.ext_getElem (by simp [tab]) fun i h1 _ => ?_
    simpa [tab, List.getElem?_eq_getElem h1] using ha i (by simp) (by simpa using h1)
@[step] theorem encode_spec (s : Slice K) (h : s.length ≤ 2 ^ 20) : hash.encode s ⦃ r => bits r.val = bitsK s.val ⦄ := by
  unfold hash.encode hash.encode_loop; step*
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bits r.val = bitsK (s.val.take k)) _ _ _ _ (by simp) (by simp [bitsK, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' r hi e hr
    have := congrArg List.length hr
    rw [length_bits, bitsK_length, List.length_take] at this
    simp only [hash.encode_loop.body, e]; step*
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by scalar_tac), bitsK, List.flatMap_append, ← bitsK, ← hr]
    simp [*]
  · intro it it' r e hr
    simpa [hash.encode_loop.body, e] using hr

end FaestRefine
