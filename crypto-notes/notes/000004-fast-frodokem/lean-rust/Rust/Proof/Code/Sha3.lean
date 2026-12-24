import Rust.Proof.Code.Bytes
import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Bytes64

/-! The functions of sha3 meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem sha3.load_le64_spec (src : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize)
    (h1 : (at_.val : Int) + 8 ≤ (Seq.len (by8 src.val) : Int)) :
    fastfrodo.sha3.load_le64 src at_ ⦃ r =>
      r.bv = le64_at (by8 src.val) (at_.val : Int) ⦄ := by
  unfold fastfrodo.sha3.load_le64
  simp only [len_by8] at h1
  simp only [lift]
  step*
  have key : ∀ (k : Nat) (h : k < w.val.length), (w.val[k]).bv = Seq.index (by8 src.val) ((at_.val : Int) + k) := by
    intro k h
    have hk : k < 8 := by scalar_tac
    rw [← Int.natCast_add, index_by8 _ _ (by omega)]
    simp [w_post, List.slice]
  clear w_post
  simp only [le64_at, asU64_u8, UScalar.bv_or, *, core.convert.num.FromU64U8.from_bv_eq, key]
  simp only [Nat.cast_zero, Int.add_zero, Nat.cast_one, Nat.cast_ofNat]

@[step] theorem sha3.le64_bytes_spec (v : Std.U64)  :
    fastfrodo.sha3.le64_bytes v ⦃ r =>
      (∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index (by8 r.val) k = asU 8 ((v.bv >>> (asU 64 (8 * k)).toNat &&& 0xff#64).toNat : Int)) ⦄ := by
  unfold fastfrodo.sha3.le64_bytes
  step*
  intro k h0 h8
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have : k < 8 := by omega
  rw [show (8 : Int) * (k : Int) = ((8 * k : Nat) : Int) by push_cast; rfl, asU64_lit _ (by omega), asU8_and,
    index_by8 _ _ (by simpa using this)]
  interval_cases k <;> simp [Aeneas.Std.Array.make, *] <;> ext i hi <;> interval_cases i <;> simp

@[step] theorem sha3.store_le64_spec (dst : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize) (v : Std.U64)
    (h1 : (at_.val : Int) + 8 ≤ (Seq.len (by8 dst.val) : Int)) :
    fastfrodo.sha3.store_le64 dst at_ v ⦃ dst' =>
      Seq.len (by8 dst'.val) = Seq.len (by8 dst.val) ∧
      (∀ (j : Int), (at_.val : Int) ≤ j ∧ j < (at_.val : Int) + 8 → Seq.index (by8 dst'.val) j = asU 8 ((v.bv >>> (asU 64 (8 * (j - (at_.val : Int)))).toNat &&& 0xff#64).toNat : Int)) ∧
      (∀ (j : Int), 0 ≤ j ∧ j < (Seq.len (by8 dst.val) : Int) ∧ ¬((at_.val : Int) ≤ j ∧ j < (at_.val : Int) + 8) → Seq.index (by8 dst'.val) j = Seq.index (by8 dst.val) j) ⦄ := by
  unfold fastfrodo.sha3.store_le64
  simp only [len_by8] at h1
  have h0 : 8 ≤ dst.length - at_.val := by scalar_tac
  step*
  · simp [*]
  obtain ⟨e1, l1⟩ := lane_post4 s2 s1 (by simp [s2_post]) lane_post1
  obtain ⟨e2, l2⟩ := s_post4 s _ s_post (l1.trans s_post1)
  rw [e1, s_post2, lane_post3, s_post3, show s2.val = bytes.val by simp [s2_post]] at e2
  obtain ⟨w1, w2, w3⟩ := index_window _ _ _ _ 8 (by simp) (by omega) e2
  rw [lane1_post]
  simp only [len_by8]
  exact ⟨w1, fun j a b => by rw [w2 j a b, bytes_post _ (by omega) (by omega)], w3⟩

@[step] theorem sha3.store_lanes_loop_spec (block : Aeneas.Std.Slice Std.U8) (words : Std.Usize)
    (lanes : Aeneas.Std.Slice Std.U64) (s : Seq u64)
    (h1 : 8 * words.val = block.length) (h2 : lanes.length = words.val) (h3 : words.val ≤ Seq.len s)
    (h4 : ∀ k : Nat, k < words.val → Seq.index (by64 lanes.val) k = Seq.index s k) :
    fastfrodo.sha3.store_lanes_loop block words lanes 0#usize ⦃ b => b.length = block.length ∧
      ∀ j : Int, 0 ≤ j ∧ j < block.length → Seq.index (by8 b.val) j = state_byte s j ⦄ := by
  unfold fastfrodo.sha3.store_lanes_loop
  apply loop.spec_decr_nat (measure := fun (_, w) => words.val - w.val)
    (inv := fun (b, w) => b.length = block.length ∧ w.val ≤ words.val ∧
      ∀ j : Int, 0 ≤ j ∧ j < 8 * w.val → Seq.index (by8 b.val) j = state_byte s j) _ _ _ _ ⟨rfl, by simp, by simp⟩
  rintro ⟨b, w⟩ ⟨i1, i2, i3⟩
  unfold fastfrodo.sha3.store_lanes_loop.body
  step*
  · refine ⟨by scalar_tac, by scalar_tac, fun j j0 j1 => ?_, by scalar_tac⟩
    by_cases hj : j < 8 * w.val
    · rw [block1_post2 j j0 (by scalar_tac) (by scalar_tac), i3 j ⟨j0, hj⟩]
    · have := lemma_lane_bytes s (8 * w.val) (j - 8 * w.val) (by omega) (by omega) (by scalar_tac) (by scalar_tac)
      rw [show 8 * (w.val : Int) + (j - 8 * w.val) = j by omega] at this
      rw [block1_post1 j (by scalar_tac) (by scalar_tac), this,
        show (8 * (w.val : Int)) / 8 = w.val by omega, ← h4 _ (by scalar_tac), index_by64 _ _ (by scalar_tac), v_post]
      rw [show (i.val : Int) = 8 * w.val by omega]

@[step] theorem sha3.store_lanes_spec (s : Aeneas.Std.Slice Std.U64) (block : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 block.val) % 8 = 0)
    (h2 : (Seq.len (by8 block.val) : Int) ≤ 8 * (Seq.len (by64 s.val) : Int)) :
    fastfrodo.sha3.store_lanes s block ⦃ block' =>
      (by8 block'.val) = state_bytes (by64 s.val) (Seq.len (by8 block.val)) ⦄ := by
  unfold fastfrodo.sha3.store_lanes
  simp only [len_by8, len_by64] at h1 h2
  step
  step
  step with sha3.store_lanes_loop_spec (s := by64 s.val)
  · intro k hk
    have : k < s.val.length := by scalar_tac
    rw [index_by64 _ _ (by scalar_tac), index_by64 _ _ this]; simp [*, List.slice]
  · apply Seq.ext <;> grind [state_bytes]

@[step] theorem sha3.permute_spec [Outside] [Contracts] (p : fastfrodo.sha3.Perm) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : p = .Kernel Outside.permutation)
    (h1 : Seq.len (by64 a.val) = LANES.toNat) :
    fastfrodo.sha3.permute p a ⦃ a' =>
      (by64 a'.val) = keccak_p (by64 a.val) ⦄ := by
  subst hc1
  unfold fastfrodo.sha3.permute
  exact Contracts.kernel_permute _ a rfl h1

@[step] theorem sha3.permute_pair_spec [Outside] [Contracts] (p : fastfrodo.sha3.Perm) (a : Aeneas.Std.Array Std.U64 50#usize)
    (hc1 : p = .Kernel Outside.permutation) :
    fastfrodo.sha3.permute_pair p a ⦃ a' =>
      group (by64 a'.val) 0 = keccak_p (group (by64 a.val) 0) ∧
      group (by64 a'.val) 1 = keccak_p (group (by64 a.val) 1) ⦄ := by
  subst hc1
  unfold fastfrodo.sha3.permute_pair
  exact Contracts.kernel_permute_pair _ a rfl trivial

end FrodoAsm.Verus.Kem
