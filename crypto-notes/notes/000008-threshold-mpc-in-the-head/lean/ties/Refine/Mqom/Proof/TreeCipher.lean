import Refine.Mqom.Proof.Basic
/-! tree.rs, the keys and the cipher -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

/-- A loop on a range that returns its state. -/
theorem state_loop {σ : Type} {body : Span × σ → Result (ControlFlow (Span × σ) σ)} (I : ℕ → σ → Prop) {a b : Usize} {s : σ}
    (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = .done s ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => I b.val r ⦄ :=
  index_loop body I _ a b s hab h0 hs fun it it' s e h => spec_mono (hd it it' s e) fun _ r => ⟨s, r, h⟩

@[step] theorem extend_blocks_spec (v : alloc.vec.Vec K) (s : Slice K) (h : v.val.length + s.val.length ≤ Usize.max) :
    v.extend_from_slice tf_core.gf128.Gf128.Insts.CoreCloneClone s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨_, h1, rfl⟩ := spec_imp_exists
    (Slice.clone_spec (clone := tf_core.gf128.Gf128.Insts.CoreCloneClone.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  split <;> rename_i e <;> simp [tf_core.gf128.Gf128.Insts.CoreCloneClone, h1] at e
  subst e
  simp

@[local step] theorem encrypt_group_spec {N : Usize} (k : K) (a : Std.Array K N) :
    tf_core.aes.Aes128.encrypt ⟨k⟩ a ⦃ r => r.val = a.val.map (cipher k) ⦄ := by
  simp [tf_core.aes.Aes128.encrypt, cipher]

theorem encrypt_spec (k : K) (l : Slice K) : tree.encrypt k l ⦃ r => r.val = l.val.map (cipher k) ⦄ := by
  simp only [tree.encrypt, tf_core.aes.Aes128.new, bind_tc_ok]
  step as ⟨groups, hg⟩
  have h0 : tree.encrypt_loop0 ⟨0#usize, groups⟩ l ⟨k⟩ (.with_capacity K l.len) ⦃ r =>
      r.val = (l.val.take (8 * groups.val)).map (cipher k) ⦄ := by
    refine state_loop (fun i (r : alloc.vec.Vec K) => r.val = (l.val.take (8 * i)).map (cipher k)) (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) (fun i it it' s hi e hs => ?_) fun it it' s e => by
        simp [tree.encrypt_loop0.body, e]
    simp only [tree.encrypt_loop0.body, e, bind_tc_ok]
    have hl : 8 * i.val + 8 ≤ l.val.length := by scalar_tac
    step*
    · simp [*]; scalar_tac
    · have : (to_slice_mut_back s2).val = s1.val := by
        rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by scalar_tac)]
      rw [this] at a_post
      exact ⟨_, rfl, by simp [*, List.slice, Nat.mul_add, List.take_add]⟩
  step with h0 as ⟨out, ho⟩
  step as ⟨n, hn⟩
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec K) => r.val = (l.val.take i).map (cipher k)) (by scalar_tac)
    (by rw [ho, hn]) (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.encrypt_loop1.body, e]) (by simp)
  simp only [tree.encrypt_loop1.body, e, bind_tc_ok]
  step*
  · simp [*]; scalar_tac
  · exact ⟨_, rfl, by rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append]; simp [*]⟩

theorem psi_bits (x : BitVec 128) : x <<< 64 ||| (x ^^^ x >>> 64) &&& .ofNat 128 (2 ^ 64 - 1) = (psi ⟨x⟩).val :=
  bv_ext fun j hj => by
    simp only [psi, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h : j < 64 <;> simp [h, hj]; omega

@[step] theorem psi_spec (u : K) : tree.psi u ⦃ r => r = psi u ⦄ := by
  simp only [tree.psi, Std.lift, bind_tc_ok]
  step*
  simp only [*, UScalar.bv_or, UScalar.bv_and, UScalar.bv_xor]
  exact congrArg GF.mk (psi_bits u.val)

theorem tweak_bits {w : Nat} (salt : K) (x : BitVec w) {s n : Nat} (h : x.toNat = s + 4 * n) :
    salt.val <<< 16 >>> 16 ||| x.setWidth 128 <<< 112 = (tweak salt s n).val := bv_ext fun j hj => by
  rw [tweak, ← h, ← BitVec.ofNat_toNat]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 112 <;> simp [h, hj] <;> grind

/-- The selector and the index. -/
def useCode : tree.Use → Nat × Nat
  | .Commit half => (half.val, 0)
  | .Derive depth => (2, depth.val)
  | .Expand block => (3, block.val)

theorem key_spec (salt : K) (e : Usize) (u : tree.Use) (h : (useCode u).1 + 4 * (e.val + 64 * (useCode u).2) < 2 ^ 16) :
    tree.key salt e u ⦃ r => r = tweak salt (useCode u).1 (e.val + 64 * (useCode u).2) ⦄ := by
  cases u <;> simp only [tree.key, useCode, Std.lift, bind_tc_ok] at h ⊢ <;> step* <;>
    simp only [*, UScalar.bv_or] <;> exact congrArg GF.mk (tweak_bits salt i6.bv (by show i6.val = _; simp [*]))

end Refine.Mqom
