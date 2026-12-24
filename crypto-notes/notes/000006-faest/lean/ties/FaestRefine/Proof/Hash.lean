import FaestRefine.Proof.HashCommit
/-! hash.rs, keys.rs and the last hash -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
variable {k : keys.PublicKey} {pk : PK E.P}
attribute [local step] Basic.new_spec Basic.absorb_spec

theorem key_from_bytes_spec (s : params.Scheme) (h : s.params = E.p) (b : Bytes 32#usize) :
    keys.PublicKey.from_bytes s b ⦃ k => k.scheme = s ∧ KeyOf E k (parseKey _ (bits b.val)) ⦄ := by
  unfold keys.PublicKey.from_bytes; step*
  have : b.val.length = 32 := b.property
  refine ⟨h, ?_, ?_⟩ <;> simp [Enc, parseKey, TfCore.toBits_ofBits, bits_take, bits_drop, *]
theorem key_to_bytes_spec (h : KeyOf E k pk) : k.to_bytes ⦃ r => bits r.val = toBits pk.x ++ toBits pk.y ⦄ := by
  unfold keys.PublicKey.to_bytes; step*
  rw [← h.x, ← h.y, ← bits_append]
  simp [*, List.setSlice!, -List.reduceReplicate, List.take_of_length_le]
theorem mu_spec (h : KeyOf E k pk) (msg : Slice U8) :
    k.mu msg ⦃ r => Enc r.val (xof .H20 (E.C.z0 pk (bits msg.val)) (2 * 128)) ⦄ := by
  have := key_to_bytes_spec E h
  unfold keys.PublicKey.mu; step*
  exact (a1_post _ (by simp [hash.MESSAGE, domain])).of_input (by simp [z0, *])
/-- What the IV and the first challenge are bound to. -/
def labelFor (pk : PK E.P) (mu : E.C.Mu) : params.Variant → E.C.Mu
  | .V3 => mu
  | .Prime => xof .Hlbl (toBits E.C.vid ++ toBits pk.x ++ toBits pk.y) _
theorem variant_eq_spec (a b : params.Variant) :
    params.Variant.Insts.CoreCmpPartialEqVariant.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [params.Variant.Insts.CoreCmpPartialEqVariant.eq] <;>
    simp [params.Variant.read_discriminant]
attribute [local step] variant_eq_spec
theorem id_spec (h : KeyOf E k pk) (hv : k.scheme.variant = .Prime) : k.scheme.id ⦃ r => Enc r.val E.C.vid ⦄ := by
  unfold params.Scheme.id; step*
  have e : i1.bv = 1 := by
    have (n) (h : n = 32 ∨ n = 64) : (1#n).signExtend 8 = 1 := by rcases h with rfl | rfl <;> decide
    rw [i1_post, hv]; exact this _ System.Platform.numBits_eq
  have := E.p_id
  rw [← h.params] at this
  have hid : k.scheme.params.id.bv = .ofNat 8 k.scheme.params.id.val := by simp
  simp only [Enc, Array.make, Array.from_val, bits_cons, bits_nil, e, vid]
  rw [hid, this]
  rcases E.cases with c | c <;> simp only [c] <;> by_cases E.em = true <;> simp only [*] <;> decide
theorem label_for_spec (h : KeyOf E k pk) (b : Bytes 32#usize) (mu : E.C.Mu) (hb : Enc b.val mu) :
    k.label_for b ⦃ r => Enc r.val (labelFor E pk mu k.scheme.variant) ⦄ := by
  have := key_to_bytes_spec E h
  unfold keys.PublicKey.label_for keys.PublicKey.label; step*
  · simpa [labelFor, b_post.1 ‹_›] using hb
  · have hv : k.scheme.variant = .Prime := by cases c : k.scheme.variant <;> simp_all
    have := id_spec E h hv
    step*
    rw [hv]
    exact (a2_post _ (by simp [hash.LABEL, domain])).of_input (by simp [*])
theorem iv_spec (a : Bytes 16#usize) (b : Bytes 32#usize) (ivpre) (lbl : E.C.Mu) (ha : Enc a.val ivpre) (hb : Enc b.val lbl) :
    hash.iv a b ⦃ r => Enc r.val (xof .H4 (E.C.zH4 ivpre lbl) 128) ⦄ := by
  unfold hash.iv; step*
  exact (a_post _ (by simp [hash.IV, domain])).of_input (by simp [zH4, *])
theorem commitment_spec (b : Slice U8) (coms : List (List E.C.Com)) (hs : E.C.Shaped coms)
    (hb : bits b.val = coms.flatMap bitsL) : hash.commitment E.p b ⦃ r => Enc r.val (hashComs E coms) ⦄ := by
  have hl := congrArg List.length hb
  rw [length_bits, ← List.take_length (l := coms), hs.1, Hash.length_take hs le_rfl, E.first_tau] at hl
  have := leaves_spec E; have := leaf_commitment_bytes_spec E; have := Hash.absorb_all_spec hs hb; have := E.sizes
  unfold hash.commitment
  rcases E.ell_cases with ⟨-, -, -, hn⟩ | ⟨-, -, -, hn⟩ <;> step* <;>
    exact (a_post _ (by simp [hash.COMMITMENT, domain])).of_input sponge1_post
theorem chall1_spec (a b : Bytes 32#usize) (M N : BitMatrix) (i : Bytes 16#usize) (lbl com : E.C.Mu) (c cmult ivpre)
    (ha : Enc a.val lbl) (hb : Enc b.val com) (hM : Rows M c) (hN : Rows N cmult) (hi : Enc i.val ivpre) :
    hash.chall1 a b M N i ⦃ r => Enc r.val (xof .H21 (E.C.z1 lbl com c cmult ivpre) (8 * 128 + 64)) ⦄ := by
  have := E.sizes
  have := matrix_to_bytes_spec hM (by dsimp only; omega) 
    (Nat.mul_lt_mul'' (show E.tau - 1 < 2 ^ 16 by omega) (show E.ell < 2 ^ 16 by omega) :)
  have := matrix_to_bytes_spec hN (by simp) (by simp)
  unfold hash.chall1; step*
  exact (a_post _ (by simp [hash.CHALL1, domain])).of_input (by simp [z1, alloc.vec.Vec.deref, *])
theorem chall2_spec (a : Bytes 136#usize) (v : vole.VoleHash) (M : BitMatrix) (ch1 : E.C.Ch1) (ut vt : Vector K 4) (d)
    (ha : Enc a.val ch1) (hu : v.u.val = ut.toList) (hv : v.v.val = vt.toList) (hM : Rows M #v[d]) :
    hash.chall2 a v M ⦃ r => Enc r.val (xof .H22 (E.C.z2 ch1 ut vt d) (3 * 128 + 64)) ⦄ := by
  have := E.sizes
  have := matrix_to_bytes_spec hM (by dsimp only; omega) (by dsimp only; omega)
  unfold hash.chall2; step*
  exact (a_post _ (by simp [hash.CHALL2, domain])).of_input (by simp [z2, bitsL, alloc.vec.Vec.deref, *])
/-- The input of the last hash. -/
def lastInput (ch2 : E.C.Ch2) (a : List K) (mu : E.C.Mu) (ctr : BitVec 32) : params.Variant → Bits
  | .V3 => E.C.z3 ch2 a ctr
  | .Prime => E.C.z3' ch2 a mu ctr
theorem output_spec (s : challenge.LastHash) (ctr : U32) :
    s.output ctr ⦃ r => Enc r.val (xof .H23 (s.input ++ toBits ctr.bv) 128) ⦄ := by
  simp only [challenge.LastHash.output, shake.Shake.Insts.CoreCloneClone.clone, shake.Shake.finish, shake.Xof.bytes, outputAt_168,
    bind_tc_ok]
  step*
  rw [Array.from_val, s4_post, s2_post, s1_post, Array.val_to_slice, a_post, to_le _ rfl, s3_post]
  exact Basic.enc_output 16 _ _ _ (by simp [hash.CHALL3, domain])
theorem last_hash_spec (v : params.Variant) (b : Bytes 56#usize) (a : Std.Array K 7#usize) (m : Bytes 32#usize)
    (ch2 : E.C.Ch2) (mu : E.C.Mu) (hb : Enc b.val ch2) (hm : Enc m.val mu) :
    challenge.LastHash.new v b a m ⦃ s => ∀ ctr : U32, challenge.LastHash.output s ctr ⦃ r =>
      Enc r.val (xof .H23 (lastInput E ch2 a.val mu ctr.bv v) 128) ⦄ ⦄ := by
  unfold challenge.LastHash.new; cases v <;> step*
  all_goals
    refine fun ctr => spec_mono (output_spec _ ctr) fun r hr => hr.of_input ?_
    simp_all [lastInput, z3, z3', alloc.vec.Vec.deref]

end FaestRefine
