import Refine.RimeEarned.Proof.Lists
/-! # Frames of hashes, and the calls of wipe.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

inductive Head | hk (tag : String) | hr (P : Params) (tag : String) | h (tag : String)
def Head.hash (φ : Fns) : Head → List Bytes → ℕ → Bytes
  | .hk t, l, n => φ.HK t l n | .hr P t, l, n => φ.HR P t l n | .h t, l, n => φ.H t l n
/-- f has taken the head and the parts. -/
def IsFrame (f : frame.Framed) : Head → List Bytes → Prop
  | .hk t, l => let s := "rime/keygen/" ++ t
    f.label.val = [] ∧ bytes f.input.val = ascii s ++ List.replicate (64 - s.length) 0 ++ framed l
  | .hr P t, l => let s := (if P.k = 6 then "rime/earned-65/" else "rime/earned-87/") ++ t
    f.label.val = [] ∧ bytes f.input.val = ascii s ++ List.replicate (64 - s.length) 0 ++ framed l
  | .h t, l => bytes f.label.val = ascii ("rime-earned/" ++ t) ∧ f.label.length < 64 ∧ bytes f.input.val = framed l
open Basics
@[step] theorem wiped_spec {T : Type} (i : zeroize.Zeroize T) (z : T) : wipe.Wiped.new i z ⦃ r => r = z ⦄ := by
  simp [wipe.Wiped.new]
theorem Basics.two_parts {α : Type} (z : α) (p t : List α) (n : ℕ) (h : p.length + t.length ≤ n) :
    ((List.replicate n z).setSlice! 0 p).setSlice! p.length t = p ++ t ++ List.replicate (n - p.length - t.length) z := by
  rw [setSlice_fit (List.replicate n z) p 0 (by simp; omega), setSlice_fit _ _ _ (by simp; omega)]
  simp [List.drop_append]
theorem Basics.headed_spec (pre tag : Slice U8) (h : pre.length + tag.length ≤ 64) : frame.Framed.headed pre tag
    ⦃ f => f.label.val = [] ∧ f.input.val = pre.val ++ tag.val ++ List.replicate (64 - pre.length - tag.length) 0#u8 ⦄ := by
  unfold frame.Framed.headed
  step*
  · scalar_tac
  · have hp : (pre.val.length : ℕ) = pre.len.val := by simp
    have ht : (tag.val.length : ℕ) = tag.len.val := by simp
    simp only [Slice.length] at h
    refine ⟨rfl, ?_⟩
    rw [w_post, s2_post2, s3_post, vec_setSlice_val, s_post2, s1_post, head_post, ← hp]
    exact two_parts _ _ _ _ h
theorem Basics.headed_frame (a t : String) (pre tag : Slice U8) (hp : bytes pre.val = ascii a) (h : bytes tag.val = ascii t)
    (hl : pre.length + tag.length ≤ 64) : frame.Framed.headed pre tag ⦃ f => (f.label.val = [] ∧
      bytes f.input.val = ascii (a ++ t) ++ List.replicate (64 - (a ++ t).length) 0 ++ framed []) ∧ f.input.length = 64 ⦄ := by
  have l1 : pre.val.length = a.length := by rw [← Rust.bytes_length, hp, ascii_length]
  have l2 : tag.val.length = t.length := by rw [← Rust.bytes_length, h, ascii_length]
  simp only [Slice.length] at hl
  refine spec_mono (headed_spec pre tag hl) fun f e => ⟨⟨e.1, ?_⟩, by
    show f.input.val.length = 64
    rw [e.2]; simp; omega⟩
  simp only [e.2, framed, bytes_append, hp, h, ascii_append, List.flatMap_nil, List.append_nil, String.length_append,
    Slice.length, l1, l2, Nat.sub_sub]
  congr 1
  simp [bytes, byte]
theorem hk_spec (tag : Slice U8) (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40) :
    frame.hk tag ⦃ f => IsFrame f (.hk t) [] ∧ f.input.length = 64 ⦄ := by
  unfold frame.hk
  simp only [lift, bind_tc_ok]
  exact headed_frame "rime/keygen/" t _ tag (by rw [Array.val_to_slice]; decide) ht (by simp at hl ⊢; omega)
theorem set_eq (a b : mldsa.params.Set) : mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq, read_discriminant, mldsa.params.Set.read_discriminant]
theorem hr_spec (set : mldsa.params.Set) (tag : Slice U8) (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40) :
    frame.hr set tag ⦃ f => IsFrame f (.hr (Mldsa.par set) t) [] ∧ f.input.length = 64 ⦄ := by
  unfold frame.hr
  rw [set_eq, bind_tc_ok]
  cases set <;> simp only [reduceCtorEq, decide_true, decide_false, reduceIte, bind_tc_ok, Bool.false_eq_true] <;> first
    | exact headed_frame "rime/earned-87/" t _ tag (by rw [Array.val_to_slice]; decide) ht (by simp at hl ⊢; omega)
    | exact headed_frame "rime/earned-65/" t _ tag (by rw [Array.val_to_slice]; decide) ht (by simp at hl ⊢; omega)
theorem h_spec (tag : Slice U8) (t : String) (ht : bytes tag.val = ascii t) (hl : tag.length ≤ 40) :
    frame.h tag ⦃ f => IsFrame f (.h t) [] ∧ f.input.length = 0 ⦄ := by
  unfold frame.h
  simp only [lift, bind_tc_ok]
  have := @usize_big
  simp only [Slice.length] at hl
  step as ⟨l, hl1⟩
  step as ⟨l1, hl2⟩
  step as ⟨w, hw⟩
  refine ⟨⟨?_, ?_, by simp [hw, framed]⟩, by simp [hw]⟩
  · show bytes l1.val = _
    rw [hl2, hl1, bytes_append, ht, ascii_append, Array.val_to_slice]; congr 1
  · show l1.val.length < 64
    rw [hl2, hl1]; simp; omega
theorem Basics.part_val (f : frame.Framed) (y : Slice U8) (hy : f.input.length + 8 + y.length ≤ Usize.max) :
    frame.Framed.part f y ⦃ g => g.label = f.label ∧ bytes g.input.val = bytes f.input.val ++ (le 8 y.val.length ++ bytes y.val) ∧
      g.input.length = f.input.length + 8 + y.length ⦄ := by
  have hy : f.input.val.length + 8 + y.val.length ≤ Usize.max := hy
  unfold frame.Framed.part
  step*
  · simp [grown_post]
  · simp [v2_post, grown_post, s1_post]; omega
  · simp [v3_post, v2_post, grown_post, s1_post]; omega
  have e : bytes a.val = le 8 y.val.length := by
    have : i5.val = y.val.length := by rw [i5_post]; simp
    rw [a_post, ← this]; exact toLE_bytes 8 i5.bv
  refine ⟨?_, by simp [v4_post, v3_post, v2_post, grown_post, s1_post]; omega⟩
  simp only [v4_post, v3_post, v2_post, grown_post, s1_post, with_capacity_val, deref_val, Array.val_to_slice, bytes_append,
    List.nil_append, e, List.append_assoc]
theorem part_spec {f hd l} (h : IsFrame f hd l) (y : Slice U8) (hy : f.input.length + 8 + y.length ≤ Usize.max) :
    frame.Framed.part f y ⦃ f' => IsFrame f' hd (l ++ [bytes y.val]) ∧ f'.input.length = f.input.length + 8 + y.length ⦄ := by
  refine spec_mono (part_val f y hy) fun g ⟨e1, e2, e3⟩ => ⟨?_, e3⟩
  have e : framed (l ++ [bytes y.val]) = framed l ++ (le 8 y.val.length ++ bytes y.val) := by simp [framed]
  cases hd <;> simp only [IsFrame, e1, e2, e] at h ⊢
  · exact ⟨h.1, by rw [h.2, List.append_assoc _ (framed l)]⟩
  · exact ⟨h.1, by rw [h.2, List.append_assoc _ (framed l)]⟩
  · exact ⟨h.1, h.2.1, by rw [h.2.2]⟩
theorem word_spec {f hd l} (h : IsFrame f hd l) (y : U16) (hy : f.input.length + 10 ≤ Usize.max) :
    frame.Framed.word f y ⦃ f' => IsFrame f' hd (l ++ [le 2 y.val]) ∧ f'.input.length = f.input.length + 10 ⦄ := by
  unfold frame.Framed.word
  simp only [lift, bind_tc_ok]
  refine spec_mono (part_spec h _ (by simp at hy ⊢; omega)) fun g hg => ⟨?_, by rw [hg.2]; simp⟩
  rw [← u16_to_le]; simpa using hg.1
theorem Basics.squeeze_spec (C : Laws φ) {f hd l} (h : IsFrame f hd l) (out : Slice U8) :
    frame.Framed.squeeze f out ⦃ r => bytes r.val = hd.hash φ l out.length ⦄ := by
  unfold frame.Framed.squeeze
  step as ⟨b, hb⟩
  cases hd
  · rw [if_pos (by rw [hb, h.1]; rfl)]
    exact spec_mono (C.shake256 _ _) fun r hr => by rw [hr, deref_val, h.2]; rfl
  · rw [if_pos (by rw [hb, h.1]; rfl)]
    exact spec_mono (C.shake256 _ _) fun r hr => by rw [hr, deref_val, h.2]; rfl
  · next t =>
    have ne : f.label.val ≠ [] := fun e => by
      have := congrArg List.length h.1
      rw [e, ascii_append] at this
      simp [ascii] at this
    rw [if_neg (by rw [hb]; simpa using ne)]
    exact spec_mono (C.labelled _ _ _ (by simpa using ne) (by simpa using h.2.1)) fun r hr => by
      rw [hr, deref_val, deref_val, h.1, h.2.2]; rfl
@[simp] theorem hash_length (hd : Head) (l : List Bytes) (n : ℕ) : (hd.hash φ l n).length = n := by
  cases hd <;> simp [Head.hash, Fns.HK, Fns.HR, Fns.H, Fns.headed]
theorem Basics.squeeze_array (C : Laws φ) {f hd l} (h : IsFrame f hd l) (s : Slice U8) {N : Usize} (a : Array U8 N)
    (hs : s.val.length = N.val) : frame.Framed.squeeze f s ⦃ r => bytes (a.from_slice r).val = hd.hash φ l N.val ⦄ := by
  refine spec_mono (squeeze_spec C h s) fun r hr => ?_
  have e : r.val.length = N.val := by rw [← Rust.bytes_length, hr]; simp [hs]
  rw [Array.from_slice_val _ _ e, hr, Slice.length, hs]
theorem public_spec (C : Laws φ) {f hd l} (h : IsFrame f hd l) (N : Usize) :
    frame.Framed.public N f ⦃ a => bytes a.val = hd.hash φ l N.val ⦄ := by
  unfold frame.Framed.public
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  exact spec_bind (squeeze_array C h _ (Array.repeat N 0#u8) (by simp)) fun r hr => (spec_ok _).2 hr
theorem secret_spec (C : Laws φ) {f hd l} (h : IsFrame f hd l) (N : Usize) :
    frame.Framed.secret N f ⦃ a => bytes a.val = hd.hash φ l N.val ⦄ := by
  unfold frame.Framed.secret
  step as ⟨o, ho⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  exact spec_bind (squeeze_array C h _ o (by simp)) fun r hr => (spec_ok _).2 hr
theorem stream_spec (C : Laws φ) {f hd l} (h : IsFrame f hd l) (n : Usize) :
    frame.Framed.stream f n ⦃ v => bytes v.val = hd.hash φ l n.val ∧ v.length = n.val ⦄ := by
  unfold frame.Framed.stream
  step as ⟨v, hv, hv'⟩
  step as ⟨o, ho⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (squeeze_spec C h _) fun r hr => (spec_ok _).2 ?_
  have e : bytes r.val = hd.hash φ l n.val := by rw [hr, ho]; congr 1
  exact ⟨e, by
    show r.val.length = _
    rw [← Rust.bytes_length, e, hash_length]⟩
theorem bytes_spec (C : Laws φ) (tk purpose j r s) (n : Usize) : frame.bytes tk purpose j r s n
    ⦃ v => bytes v.val = φ.stream (bytes tk.val) purpose.val j.val r.val s.val n.val ∧ v.length = n.val ⦄ := by
  unfold frame.bytes
  simp only [lift, bind_tc_ok]
  have := @usize_big
  refine spec_bind (h_spec _ "draw" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (word_spec h3 _ (by simp [l3, l2, l1, l0]; omega)) fun f4 ⟨h4, l4⟩ => ?_
  refine spec_bind (part_spec h4 _ (by simp [l4, l3, l2, l1, l0]; omega)) fun f5 ⟨h5, _⟩ => ?_
  refine spec_mono (stream_spec C h5 n) fun v ⟨e, e'⟩ => ⟨?_, e'⟩
  rw [e, Fns.stream, le_one, le_one]
  simp [Head.hash]
@[step] theorem cut_spec (N : Usize) (b : Slice U8) (i : Usize) (h : i.val + N.val ≤ b.length) :
    wipe.cut N b i ⦃ a => a.val = part b.val i.val N.val ⦄ := by
  unfold wipe.cut
  step as ⟨o, ho⟩
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  · simp only [Slice.length, hs, ho] at *; simp; omega
  rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, List.slice, part]
  simp
theorem Basics.same_loop_spec (a b : Slice U8) (n : Usize) (ha : n.val ≤ a.val.length) (hb : n.val ≤ b.val.length) :
    wipe.same_loop ⟨0#usize, n⟩ a b 0#u8 ⦃ d => d.val = 0 ↔ ∀ j < n.val, a.val[j]! = b.val[j]! ⦄ := by
  unfold wipe.same_loop
  refine index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' d hi e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index a i (by omega)) fun x hx => spec_bind (slice_index b i (by omega)) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, h, Nat.forall_lt_succ_right, ← hx, ← hy]
    exact and_congr_right fun _ => ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  · intro it it' d e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem same_spec (a b : Slice U8) : wipe.same a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold wipe.same
  dsimp only
  split_ifs with h
  · have : a.val.length ≠ b.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨fun e => (by cases e), fun e : a.val = b.val => absurd (by rw [e]) this⟩
  · have hl : a.val.length = b.val.length := by scalar_tac
    refine spec_bind (same_loop_spec a b _ (by simp) (by simp [hl])) fun d hd => ?_
    step as ⟨x, hx⟩
    rw [hx, ct.open, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
    exact hd.trans ⟨fun h => ext_get hl (by simpa using h), fun h j _ => by rw [h]⟩
@[step] theorem xor_spec (out y : Slice U8) (h : out.length = y.length) :
    wipe.xor out y ⦃ r => bytes r.val = xorBytes (bytes out.val) (bytes y.val) ∧ r.length = out.length ⦄ := by
  have h : out.val.length = y.val.length := h
  unfold wipe.xor wipe.xor_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u.val = (out.val[j]!).val ^^^ (y.val[j]!).val) _ _ out (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl _ h2
    unfold wipe.xor_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < out.val.length := by simpa using hi
    refine spec_bind (slice_index y i (by omega)) fun a ha => spec_bind (slice_index s i (by omega)) fun b hb => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, b ^^^ a, by rw [UScalar.val_xor, hb, ha, h2 _ (.inr le_rfl)], by rw [hs']; simp, rfl⟩
  · intro it it' s e
    unfold wipe.xor_loop.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    refine ⟨List.ext_getElem (by simp [xorBytes]; omega) fun j h2 h3 => Fin.ext ?_, hl⟩
    have hj : j < out.val.length := by simpa [hl] using h2
    have := h1 j (by simp) (by simpa using hj)
    rw [getElem!_pos _ j (by omega), getElem!_pos _ j hj, getElem!_pos _ j (by omega)] at this
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt (byte _).isLt).symm
end Refine.RimeEarned
