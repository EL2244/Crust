import FaestRefine.Proof.Basic
import Faest.Proof.CSConv
/-! tree.rs: the generator and the leaf hash -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem prg_input_spec (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (t c : U32) :
    tree.prg_input b t c ⦃ r => r = ⟨ivAdd iv t.val c.val⟩ ⦄ := by
  unfold tree.prg_input
  step
  simp only [gf128.Gf128.add_words, spec_ok, *, Faest.ofBits_toBits]
  refine congrArg GF.mk (bv_ext fun i hi => ?_)
  simp only [ivAdd, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, U32.ofNat_bv,
    ← U32.bv_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  erw [BitVec.add_zero, BitVec.add_zero]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem prg_spec (N : Usize) (hN : N.val ≤ 16) (seed : K) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) (t : U32) :
    tree.prg N seed b t ⦃ r => r.val = tab N.val fun j => ⟨Faest.aes 128 seed.val (ivAdd iv t.val j)⟩ ⦄ := by
  unfold tree.prg tree.prg_loop
  step
  refine spec_bind (fill_loop _ (fun j (x : K) => x = ⟨ivAdd iv t.val j⟩) 0#usize N _ (by simp) le_rfl ?_ ?_) fun a ⟨ha, _⟩ => ?_
  · intro i it it' x _ hi e _ _
    simp only [tree.prg_loop.body, e, bind_tc_ok]
    step
    step with prg_input_spec b iv h
    step
    rw [a_post, g_post, show r.val = i.val by scalar_tac]
  · intro it it' x e; simp [tree.prg_loop.body, e]
  · simp only [aes.encrypt_once, aes.Aes128.encrypt, spec_ok, Array.from_val]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < a.val.length := by simpa using h1
    rw [List.getElem_map, getElem_tab, ← getElem!_pos a.val j hj, ha j (by simp) (by simpa using hj)]

/-- Bit `r` of the output lies in block `r / 128`. -/
theorem getLsbD_prg (seed : E.C.Key) (iv : BitVec 128) (t m r : Nat) :
    (E.C.prg seed iv t m).getLsbD r = (decide (r < m) && (Faest.aes 128 seed (ivAdd iv t (r / 128))).getLsbD (r % 128)) := by
  rw [Ctx.prg, joinBlocks, BitVec.getLsbD_ofNat, testBit_xorNat]
  by_cases hr : r < m <;> simp only [hr, decide_true, decide_false, Bool.true_and, Bool.false_and]
  rw [parity_single (k := r / 128) (by omega) fun j _ hj => ?_, Nat.testBit_shiftLeft, Nat.mod_def, decide_eq_true (by omega)]
  · rfl
  · rw [Nat.testBit_shiftLeft, BitVec.testBit_toNat]
    by_cases c : r ≥ 128 * j
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]
    · simp [c]

theorem getD_bitsK {n : Nat} (hn : 0 < n) (l : List (GF n)) (i : Nat) :
    (bitsK l).getD i false = (l.getD (i / n) 0).val.getLsbD (i % n) := by
  induction l generalizing i with
  | nil => simp [bitsK]
  | cons a l ih =>
    rw [bitsK_cons, List.getD_eq_getElem?_getD]
    by_cases h : i < n
    · rw [List.getElem?_append_left (by simpa), ← List.getD_eq_getElem?_getD, toBits_getD, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h)
      rw [List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD, toBits_length, Nat.add_sub_cancel, ih,
        Nat.add_div_right _ hn, Nat.add_mod_right]; rfl
/-- Blocks that hold the bits of `x` encode `x`. -/
theorem bitsK_eq {n : Nat} {l : List K} {x : BitVec n} (hl : 128 * l.length = n)
    (h : ∀ j < l.length, ∀ i < 128, (l.getD j 0).val.getLsbD i = x.getLsbD (128 * j + i)) : bitsK l = toBits x := by
  rw [← Faest.toBits_ofBits (n := n) (l := bitsK l) (by simp; omega)]
  refine congrArg _ (bv_ext fun i hi => ?_)
  rw [getLsbD_ofBits, getD_bitsK (by omega), h _ (by omega) _ (by omega), Nat.div_add_mod]; simp [hi]

theorem split_word (a k : Nat) : a = a % 2 ^ k ^^^ (a >>> k) <<< k := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases c : i < k <;> simp [c, Nat.not_le.2, Nat.le_of_not_lt]

/-- The product of a short and a long polynomial, reduced: the top word of `C` folds back once. -/
theorem fold_product {s u A B C : Nat} (hu : clmul s u = A ^^^ B <<< 128 ^^^ C <<< 256)
    (hA : A < 2 ^ 256) (hB : B < 2 ^ 256) (hC : C < 2 ^ 256) :
    pmod (clmul s u) (modulus 384) = A ^^^ B <<< 128 ^^^ (C % 2 ^ 128) <<< 256 ^^^ clmul (C >>> 128) 4109 := by
  have hc : C >>> 128 < 2 ^ 128 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine pmod_unique (modulus_ne_zero _) ⟨C >>> 128, ?_⟩ ?_
  · rw [hu, show modulus 384 = 2 ^ 384 ^^^ 4109 by decide +kernel, clmul_xor_right, clmul_two_pow]
    conv_lhs => lhs; rw [split_word C 128, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, ← Nat.xor_assoc]
    rw [xor4, Nat.xor_self, Nat.zero_xor]
  · rw [log2_modulus]
    have := clmul_lt (b := 4109) (j := 12) hc (by decide)
    have := Nat.mod_lt C (Nat.two_pow_pos 128)
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) ?_) ?_ <;> try rw [Nat.shiftLeft_eq]
    all_goals omega

theorem leaf_hash_spec (seed : K) (b : Bytes 48#usize) (uh : BitVec (3 * 128)) (h : Enc b.val uh) :
    tree.leaf_hash seed b ⦃ r => bitsK r.val = toBits (E.C.leafHash uh seed.val 0) ⦄ := by
  simp only [tree.leaf_hash, gf128.Gf128.carryless_mul, bind_tc_ok]
  step*
  have key : ∀ i < 3, ofBits 128 ((bits s.val).drop (128 * i)) = uh.extractLsb' (128 * i) 128 := fun i hi => by
    rw [← extract_ofBits (n := 3 * 128) _ (by omega), s_post, Array.val_to_slice, h, Faest.ofBits_toBits]
  have lt (x : BitVec 128) := clmul_lt (j := 128) seed.val.isLt (Nat.lt_trans x.isLt (by decide))
  have e : (E.C.leafHash uh seed.val 0).toNat = pmod (clmul seed.val.toNat uh.toNat) (modulus 384) := by
    simp only [leafHash, GF.val_add]
    erw [BitVec.xor_zero, GF.toNat_mul, BitVec.toNat_setWidth_of_le (by decide)]
  have hu : uh.toNat = g.val.toNat ^^^ g1.val.toNat <<< 128 ^^^ g2.val.toNat <<< 256 := by
    simp only [g_post, g1_post, g2_post, key1_post, getElem_tab, key _ (by decide : 0 < 3), key _ (by decide : 1 < 3),
      key _ (by decide : 2 < 3)]
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    grind
  rw [fold_product (by rw [hu, clmul_xor_right, clmul_xor_right, clmul_shiftLeft_right, clmul_shiftLeft_right])
    (lt _) (lt _) (lt _)] at e
  have e3 : g3.val.toNat = clmul seed.val.toNat g2.val.toNat >>> 128 := by
    have := lt g2.val
    simp [g3_post, Array.make, Nat.shiftRight_eq_div_pow]; omega
  refine bitsK_eq (by simp) fun j hj i hi => ?_
  rw [← BitVec.testBit_toNat (E.C.leafHash ..), e, ← e3]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
  all_goals
    simp only [Array.make, Array.from_val, List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, g7_post, g12_post, g15_post, g5_post, g6_post, g8_post, g9_post, g10_post, g11_post, g13_post,
      g14_post, g4_post, GF.val_add, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    have top (x : BitVec 128) := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (lt x) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 256 i)))
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (clmul_lt (b := 4109) (j := 128) g3.val.isLt (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 256 i)))
    simp [hi, top, this, show ¬ 128 ≤ i by omega, show ¬ 256 ≤ i by omega, show ¬ 256 ≤ 128 + i by omega,
      show 128 ≤ 256 + i by omega, show 256 + i - 128 = 128 + i by omega, show (U128.bv 4109#u128).toNat = 4109 from rfl]

end FaestRefine
