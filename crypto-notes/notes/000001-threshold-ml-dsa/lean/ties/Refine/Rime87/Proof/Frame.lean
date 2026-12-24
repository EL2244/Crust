import Refine.Rime87.Abs
import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.Wire
import Refine.Rime87.Proof.Wipe
import Refine.Rime87.Proof.Pack
/-! # Framed inputs of the hash, and the hashes of FIPS 204 that frame.rs computes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

omit X in
theorem vec_setSlice_val {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (s : List α) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp only [alloc.vec.Vec.setSlice!]
  exact Slice.setSlice!_val _ _ _
omit X in
theorem setSlice_fit {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (by omega : s.length ≤ l.length - i), List.take_length]
omit X in
theorem two_parts {α : Type} (z : α) (p t : List α) (n : ℕ) (h : p.length + t.length ≤ n) :
    ((List.replicate n z).setSlice! 0 p).setSlice! p.length t = p ++ t ++ List.replicate (n - p.length - t.length) z := by
  rw [setSlice_fit (List.replicate n z) p 0 (by simp; omega), setSlice_fit _ _ _ (by simp; omega)]
  simp [List.drop_append]
omit X in
theorem new_spec (pre tag : Slice U8) (h : pre.length + tag.length ≤ 64) : frame.Framed.new pre tag
    ⦃ f => f.input.val = pre.val ++ tag.val ++ List.replicate (64 - pre.length - tag.length) 0#u8 ⦄ := by
  unfold frame.Framed.new
  step*
  · scalar_tac
  · have hp : (pre.val.length : ℕ) = pre.len.val := by simp
    have ht : (tag.val.length : ℕ) = tag.len.val := by simp
    simp only [Slice.length] at h
    rw [w_post, s2_post2, s3_post, vec_setSlice_val, s_post2, s1_post, head_post, ← hp]
    exact two_parts _ _ _ _ h
omit X in
theorem ascii_length (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
omit X in
theorem ascii_append (a b : String) : ascii (a ++ b) = ascii a ++ ascii b := by simp [ascii, String.toList_append]
omit X in
theorem new_frame (a nm : String) (pre tag : Slice U8) (hp : bytes pre.val = ascii a) (h : bytes tag.val = ascii nm)
    (hl : a.length + nm.length ≤ 64) : frame.Framed.new pre tag ⦃ f => IsFrame f (a ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have l1 : pre.val.length = a.length := by rw [← Rust.bytes_length, hp, ascii_length]
  have l2 : tag.val.length = nm.length := by rw [← Rust.bytes_length, h, ascii_length]
  refine spec_mono (new_spec pre tag (by simp only [Slice.length]; omega)) fun f e => ⟨?_, by rw [e]; simp; omega⟩
  simp only [IsFrame, e, Encoding.frame, bytes_append, hp, h, ascii_append, List.flatMap_nil, List.append_nil, String.length_append,
    Slice.length, l1, l2, Nat.sub_sub]
  congr 1
  simp [bytes, byte]
omit X in
@[step] theorem hk_frame (nm : String) (tag : Slice U8) (h : bytes tag.val = ascii nm) (hl : nm.length ≤ 40) :
    frame.hk tag ⦃ f => IsFrame f ("rime/keygen/" ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  unfold frame.hk
  simp only [lift, bind_tc_ok]
  exact new_frame "rime/keygen/" nm _ tag (by rw [Array.val_to_slice]; decide) h (by have : "rime/keygen/".length = 12 := by decide
                                                                                     omega)
@[step] theorem h_frame (nm : String) {row : params.Row} (hr : IsRow row ρ) (tag : Slice U8) (h : bytes tag.val = ascii nm)
    (hl : nm.length ≤ 40) : frame.h row tag ⦃ f => IsFrame f (pre ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have hs : params.Suite.set row.suite = ok 87#u8 := by rw [hr.suite, suiteName]; split_ifs <;> rfl
  have hh : params.Suite.shaped row.suite = ok false := by rw [hr.suite, suiteName]; split_ifs <;> rfl
  have := pre_length
  unfold frame.h
  simp only [hr.form, hs, hh, bind_tc_ok, Bool.false_eq_true, if_false]
  by_cases e : Form.mode = .flags <;> simp only [formName, e, if_true, if_false] <;>
    refine Eq.mpr (congrArg (fun x => x ⦃ _ ⦄) (bind_tc_ok _ _)) (new_frame pre nm _ tag ?_ h (by omega)) <;>
    rw [Array.val_to_slice, pre] <;> simp only [e, if_true, if_false] <;> decide
@[step] theorem part_frame {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (x : Slice U8)
    (hl : f.input.val.length + 8 + x.val.length ≤ Usize.max) : frame.Framed.part f x
    ⦃ g => IsFrame g head (parts ++ [bytes x.val]) ∧ g.input.val.length = f.input.val.length + 8 + x.val.length ⦄ := by
  unfold frame.Framed.part
  step*
  · simp [grown_post]
  · simp [v2_post, grown_post, s1_post]; omega
  · simp [v3_post, v2_post, grown_post, s1_post]; omega
  have e : bytes a.val = le64 x.val.length := by
    have : i5.val = x.val.length := by rw [i5_post]; simp
    rw [a_post, le64_eq, ← this]; exact toLE_bytes 8 i5.bv
  refine ⟨?_, by simp [v4_post, v3_post, v2_post, grown_post, s1_post]; omega⟩
  unfold IsFrame at hf ⊢
  simp only [v4_post, v3_post, v2_post, grown_post, s1_post, with_capacity_val, deref_val, Array.val_to_slice, bytes_append,
    List.nil_append, hf, e, Encoding.frame, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Rust.bytes_length, List.append_assoc]
@[step] theorem word_frame {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (x : U16)
    (hl : f.input.val.length + 10 ≤ Usize.max) : frame.Framed.word f x
    ⦃ g => IsFrame g head (parts ++ [le16 x.val]) ∧ g.input.val.length = f.input.val.length + 10 ⦄ := by
  unfold frame.Framed.word
  simp only [lift, bind_tc_ok]
  refine spec_mono (part_frame hf _ (by simp; omega)) fun g hg => ⟨?_, by rw [hg.2]; simp⟩
  rw [le16_eq, ← u16_to_le]; simpa using hg.1
/-- SHAKE256 into an array, and into a vector. -/
theorem shake_array (hX : Computes φ O) (y s : Slice U8) {N : Usize} (a : Array U8 N) (hs : s.val.length = N.val) :
    hash.shake256 y s ⦃ r => bytes (a.from_slice r).val = first (O.shake256 (bytes y.val)) N.val ⦄ := by
  refine spec_mono (hX.shake256 y _) fun r hr => ?_
  have l : r.val.length = N.val := by rw [← Rust.bytes_length, hr]; simp [first, hs]
  rw [Array.from_slice_val _ _ l, hr, Slice.length, hs]
theorem shake_vec (hX : Computes φ O) (y : Slice U8) (v : alloc.vec.Vec U8) {n : ℕ} (h : v.val.length = n) : (do
    let (s, back) ← lift (alloc.vec.Vec.deref_mut v)
    let r ← hash.shake256 y s
    ok (back r) : Result (alloc.vec.Vec U8)) ⦃ r => bytes r.val = first (O.shake256 (bytes y.val)) n ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  exact spec_bind (hX.shake256 _ _) fun r hr => (spec_ok _).2 (h ▸ hr)
@[step] theorem public_frame (hX : Computes φ O) {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (N : Usize) :
    frame.Framed.public N f ⦃ r => bytes r.val = first (O.shake256 (frame head parts)) N.val ⦄ := by
  unfold frame.Framed.public
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  refine spec_bind (shake_array hX _ _ (Array.repeat N 0#u8) (by simp)) fun r hr => (spec_ok _).2 ?_
  rw [hr, deref_val, hf]
@[step] theorem secret_frame (hX : Computes φ O) {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (N : Usize) :
    frame.Framed.secret N f ⦃ r => bytes r.val = first (O.shake256 (frame head parts)) N.val ⦄ := by
  unfold frame.Framed.secret
  step as ⟨o, ho⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  refine spec_bind (shake_array hX _ _ o (by simp)) fun r hr => (spec_ok _).2 ?_
  rw [deref_val, hf] at hr; exact hr
@[step] theorem stream_frame (hX : Computes φ O) {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (n : Usize) :
    frame.Framed.stream f n ⦃ r => bytes r.val = first (O.shake256 (frame head parts)) n.val ⦄ := by
  unfold frame.Framed.stream
  step as ⟨v, hv, hv'⟩
  step as ⟨o, ho⟩
  refine spec_mono (shake_vec hX _ o (n := n.val) (by simp [ho, hv])) fun r hr => ?_
  rw [hr, deref_val, hf]

/-- The first counter of F for the parties i and j: 256 pairNumber. -/
@[step] theorem pair_number_spec (i j : U16) (hi : i.val < 2 ^ 12) (hj : j.val < 2 ^ 12) : frame.pair_number i j
    ⦃ r => r.val = 256 * (min i.val j.val + 2 ^ 12 * max i.val j.val) ⦄ := by
  have key (a b : U16) (ha : a.val < 2 ^ 12) (hb : b.val < 2 ^ 12) : (do
      let i1 ← lift (core.convert.num.FromU32U16.from a)
      let i2 ← i1 <<< 8#i32
      let i3 ← lift (core.convert.num.FromU32U16.from b)
      let i4 ← i3 <<< 20#i32
      ok (i2 ||| i4) : Result U32) ⦃ r => r.val = 256 * (a.val + 2 ^ 12 * b.val) ⦄ := by
    simp only [lift, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    simp only [core.convert.num.FromU32U16.from_val_eq, Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits] at hx hy
    rw [Nat.mod_eq_of_lt (by omega)] at hx hy
    rw [Scalar.or_high (k := 20) (v := b.val) (by omega) hy, hx]; omega
  unfold frame.pair_number
  split_ifs with h
  · simp only [bind_tc_ok]
    refine spec_mono (key i j hi hj) fun r e => ?_
    have : i.val < j.val := by scalar_tac
    rw [e, min_eq_left this.le, max_eq_right this.le]
  · simp only [bind_tc_ok]
    refine spec_mono (key j i hj hi) fun r e => ?_
    have : j.val ≤ i.val := by scalar_tac
    rw [e, min_eq_right this, max_eq_left this]
theorem pair_number_parties {a b : U16} {i j : Fin ρ.n} (ha : IsParty a i) (hb : IsParty b j) (hn : ρ.n ≤ 16) :
    frame.pair_number a b ⦃ r => r.val = 256 * pairNumber (G := G φ κ) i j ⦄ := by
  unfold IsParty at ha hb
  have := i.isLt; have := j.isLt
  refine spec_mono (pair_number_spec a b (by omega) (by omega)) fun r e => ?_
  rw [e, ha, hb]; rfl
/-- The first eight bytes of F at the counters 0 to count - 1, each as an integer. -/
@[step] theorem coins_spec (hX : Computes φ O) (k : Array U8 32#usize) (label : Array U8 64#usize) (count : Usize)
    (h : count.val ≤ 2 ^ 16) : frame.coins k label count
    ⦃ r => r.val.map (·.val) = (List.range count.val).map fun j => Rime.le (B.take 8 (φ.F (key k) 5 j (dig label))) ⦄ := by
  unfold frame.coins
  refine spec_bind (hX.f k _ _ count label (by simp; omega) h) fun blocks hb => ?_
  step as ⟨v, hv, hv'⟩
  step as ⟨o, ho⟩
  have hl : blocks.val.length = count.val := by simpa using congrArg List.length hb
  unfold frame.coins_loop
  refine index_loop _ (fun m (s : _ × alloc.vec.Vec U64) => s.1 = blocks ∧ s.2.val.length = count.val ∧
    ∀ j < m, (s.2.val[j]!).val = Rust.number ((bytes (blocks.val[j]!).val).take 8)) _ _ _ _ (by simp) ⟨rfl, by simp [ho, hv], by simp⟩ ?_ ?_
  · rintro i it it' ⟨bl, out⟩ hi e ⟨rfl, h1, h2⟩
    unfold frame.coins_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at hl h1 h2
    step*
    refine ⟨_, rfl, rfl, by simp [index_mut_back_post, h1], fun j hj => ?_⟩
    simp only [index_mut_back_post, alloc.vec.Vec.set_val_eq]
    rw [get_set _ _ _ _ (by omega)]
    split_ifs with c
    · have : i = core.num.U64.from_le_bytes (to_slice_mut_back s2) := Scalar.ueq i_post
      rw [this, u64_from_le, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s2_post]; exact s1_post1), s2_post, s1_post, c,
        getElem!_pos _ _ (by omega), ← a_post, ← bytes_take]
      simp [List.slice]
    · exact h2 j (by omega)
  · rintro it it' ⟨bl, out⟩ e ⟨rfl, h1, h2⟩
    unfold frame.coins_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at hl h1 h2 hb
    refine List.ext_getElem (by simp [h1]) fun j a b => ?_
    have hj : j < count.val := by simpa using b
    have e := congrArg (·[j]?) hb
    simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem (hl ▸ hj), Option.map_some, Option.some.injEq,
      frame.COIN] at e
    have := h2 j hj
    rw [getElem!_pos _ j (by omega), getElem!_pos _ j (by omega)] at this
    simp only [List.getElem_map, List.getElem_range, this]
    rw [show φ.F (key k) 5 j (dig label) = _ from (by simpa using e.symm), le_number]
    congr 1
    exact (take_fixed _ (by simp) (by decide)).symm
@[step] theorem key_hash_spec (hX : Computes φ O) (pk : Slice U8) : frame.key_hash pk
    ⦃ r => bytes r.val = first (O.shake256 (bytes pk.val)) 64 ⦄ := by
  unfold frame.key_hash
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  exact spec_bind (shake_array hX _ _ _ (by simp)) fun r hr => (spec_ok _).2 hr
@[step] theorem message_hash_spec (hX : Computes φ O) (tr : Array U8 64#usize) (ctx msg : Slice U8) (hc : ctx.length < 256)
    (hl : 66 + ctx.length + msg.length ≤ Usize.max) : frame.message_hash tr ctx msg
    ⦃ r => bytes r.val = first (O.shake256 (bytes tr.val ++ format (bytes ctx.val) (bytes msg.val))) 64 ⦄ := by
  unfold frame.message_hash
  simp only [Slice.length] at hc hl
  step*
  · simp [input1_post, input_post, s_post]; omega
  · simp [input2_post, input1_post, input_post, s_post]; omega
  · simp [input3_post, input2_post, input1_post, input_post, s_post]; omega
  refine spec_bind (shake_array hX _ _ (Array.repeat 64#usize 0#u8) (by simp [s2_post])) fun r hr => (spec_ok _).2 ?_
  have e : byte i1 = .ofNat 256 ctx.val.length := Fin.ext (by
    rw [byte_val, i1_post, UScalar.cast_val_eq]; simp)
  rw [to_slice_mut_back_post, hr, deref_val, input4_post, input3_post, input2_post, input1_post, input_post, s_post]
  simp [format, e, show byte 0#u8 = 0 from rfl]
@[step] theorem commitment_hash_spec (hX : Computes φ O) {l : params.Level} (hl : Is87 l) (mu : Array U8 64#usize)
    (w1 : Slice Poly) {x : Vec 8 (ZMod 16)} (hw : w1.val.length = 8 ∧ ∀ i : Fin (8 * 256), coef w1.val i = (x i).val) :
    frame.commitment_hash l mu w1 ⦃ r => bytes r.val = first (O.shake256 (bytes mu.val ++ w1Encode x)) 64 ⦄ := by
  unfold frame.commitment_hash
  step*
  refine spec_mono (shake_vec hX _ out (n := 64) (by simp [out_post, hl.hash])) fun r hr => ?_
  rw [hr, deref_val, input1_post, input_post, s_post, Array.val_to_slice, w1Encode_form]
  refine congrArg (fun y => first (O.shake256 (bytes mu.val ++ y)) 64) (bitPack_congr (m := 8) hw.1 fun i => ?_)
  have e := hw.2 i
  have := (x i).val_lt
  simp only [Fin.val_cast]
  omega
end Rime.Mldsa87.MaskedForm.Tie
