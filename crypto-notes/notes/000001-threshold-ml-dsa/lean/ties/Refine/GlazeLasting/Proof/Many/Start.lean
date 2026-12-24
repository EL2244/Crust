import Refine.GlazeLasting.Proof.Sponges.Soak
/-! # The start of a stream: its padded input, and the state before the last permutation -/
noncomputable section
namespace Refine.GlazeLasting.Many
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open Glaze (Flow strings label)
open Sponges

theorem after_spec (b : Slice U8) (h : b.val.length % 136 = 0) (h0 : 0 < b.val.length) :
    zq.many.Start.after b ⦃ r => keccakP 24 (st r) = absorbP 136 24 (bytes b.val) ⦄ := by
  unfold zq.many.Start.after zq.many.Start.after_loop
  step as ⟨n, hn⟩
  simp only [Slice.len_val, Slice.length] at hn
  refine spec_bind (index_loop _ (fun k a => (if k = 0 then st a else keccakP 24 (st a)) = blocks 136 (keccakP 24) (bytes b.val) k)
    (fun a => keccakP 24 (st a) = blocks 136 (keccakP 24) (bytes b.val) n.val) _ _ _ (by simp) st_zero ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro k it it' a hk e g
    simp only [zq.many.Start.after_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun a1 => st a1 = blocks 136 (keccakP 24) (bytes b.val) k.val) ?_ fun a1 h1 => ?_
    · split
      · rw [if_neg (by scalar_tac)] at g
        exact spec_mono (keccak_p_spec a 24#usize (by simp)) fun r hr => hr.trans g
      · rw [if_pos (by scalar_tac)] at g
        exact (spec_ok _).2 g
    · refine spec_bind (soak_spec a1 b k (by simp only [Slice.length]; omega)) fun a2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg (by omega), blocks_succ, h2, h1]
  · intro it it' a e g
    simp only [zq.many.Start.after_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by omega)] at g⟩
  · rw [hr, absorbP_eq, bytes_length, hn]

theorem size_spec (s : Slice U8) (h : s.val.length < 2 ^ 29) : zq.many.string_loop s 1#usize ⦃ n => n.val ≤ 4 ∧ Encode.Width (8 * s.val.length) n.val ⦄ := by
  unfold zq.many.string_loop
  have big := usize_big
  apply loop.spec_decr_nat (fun n => 4 - n.val) (fun n => 1 ≤ n.val ∧ n.val ≤ 4 ∧ (n.val = 1 ∨ 256 ^ (n.val - 1) ≤ 8 * s.val.length))
  · rintro n ⟨h1, h2, h3⟩
    unfold zq.many.string_loop.body
    split
    · dsimp only
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with Usize.ShiftRight_spec i1 i2 (by have := System.Platform.numBits_eq; scalar_tac) as ⟨i3, e3, _⟩
      simp only [Slice.len_val, Slice.length] at e1
      rw [e2, Encode.shift_eq, e1] at e3
      have pos : 0 < 256 ^ n.val := by positivity
      split
      · rename_i c
        step as ⟨m, hm⟩
        have : i3.val ≠ 0 := by scalar_tac
        refine ⟨by omega, by scalar_tac, .inr ?_, by scalar_tac⟩
        rw [hm, Nat.add_sub_cancel]
        by_contra d
        exact this (e3.trans (Nat.div_eq_of_lt (by omega)))
      · rename_i c
        have : i3.val = 0 := by scalar_tac
        rw [e3, Nat.div_eq_zero_iff] at this
        exact (spec_ok _).2 ⟨h2, h1, by omega, h3⟩
    · have : n.val = 4 := by scalar_tac
      exact (spec_ok _).2 ⟨h2, h1, by rw [this]; omega, h3⟩
  · simp
theorem u32_to_be (a : U32) : bytes (core.num.U32.to_be_bytes a).val = (le 4 a.val).reverse := by
  rw [← u32_to_le]
  simp [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]
theorem string_spec (out : alloc.vec.Vec U8) (s : Slice U8) (h : s.val.length < 2 ^ 29) (ho : out.val.length + s.val.length < 2 ^ 31) :
    zq.many.string out s ⦃ r => bytes r.val = bytes out.val ++ encodeString (bytes s.val) ∧ r.val.length ≤ out.val.length + s.val.length + 5 ⦄ := by
  unfold zq.many.string
  have big := usize_big
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .U32 s.len).val = s.val.length := by rw [UScalar.cast_val_eq]; simp only [Slice.len_val, Slice.length]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i2, e2⟩
  step with size_spec s h as ⟨n, n4, hw⟩
  step as ⟨o1, g1⟩
  step as ⟨i4, e4⟩
  step as ⟨s1, t1, t2⟩
  have l1 : s1.val.length = n.val := by simp at t2; omega
  step with extend_spec o1 s1 (by simp [g1, l1]; omega) as ⟨o2, g2⟩
  refine spec_mono (extend_spec o2 s (by simp [g2, g1, l1]; omega)) fun o3 g3 => ⟨?_, by simp [g3, g2, g1, l1]; omega⟩
  rw [g3, g2, g1, encodeString, bytes_length, Encode.leftEncode_eq hw]
  simp only [bytes_append, List.append_assoc, List.cons_append, bytes_cons, List.nil_append]
  congr 2
  · exact Fin.ext (by rw [byte_val, UScalar.cast_val_eq]; rfl)
  congr 1
  rw [t1, bytes_drop, to_slice_val, u32_to_be, e2, c, e4]
  have := hw.1
  generalize n.val = m at *
  interval_cases m <;> simp [le, List.range_succ]
theorem resize_spec (v : alloc.vec.Vec U8) (n : Usize) (h : v.val.length ≤ n.val) :
    alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 ⦃ r => r.val = v.val ++ List.replicate (n.val - v.val.length) 0#u8 ⦄ := by
  refine spec_mono (alloc.vec.Vec.resize_spec _ _ _ _ rfl) fun w hw => ?_
  rw [hw, List.resize, if_pos (by omega), List.take_of_length_le h]
theorem bytes_zeros (n : ℕ) : bytes (List.replicate n 0#u8) = List.replicate n 0 := by rw [bytes, List.map_replicate]; rfl
theorem padded_spec (out : alloc.vec.Vec U8) (first : Slice U8) (second : Option (Slice U8)) (h : out.val.length % 136 = 0) (ho : out.val.length < 2 ^ 12)
    (h1 : first.val.length ≤ 32) (h2 : ∀ s ∈ second, s.val.length < 2 ^ 10) :
    zq.many.padded out first second ⦃ r => r.val.length ≤ out.val.length + 1300 ∧
      bytes r.val = bytes out.val ++ bytepad (encodeString (bytes first.val) ++ (second.map fun s => encodeString (bytes s.val)).getD []) 136 ⦄ := by
  unfold zq.many.padded
  have big := usize_big
  simp only [lift, bind_tc_ok]
  step as ⟨o1, g1⟩
  have l1 : o1.val.length = out.val.length + 2 := by simp [g1]
  step with string_spec o1 first (by omega) (by omega) as ⟨o2, g2, l2⟩
  refine spec_bind (Pₘ := fun o3 => bytes o3.val = bytes o2.val ++ (second.map fun s => encodeString (bytes s.val)).getD [] ∧ o3.val.length ≤ o2.val.length + 1030) ?_
    fun o3 ⟨g3, l3⟩ => ?_
  · cases second with
    | none => exact (spec_ok _).2 ⟨by simp, by omega⟩
    | some s => have := h2 s rfl; exact spec_mono (string_spec o2 s (by omega) (by omega)) fun r ⟨a, b⟩ => ⟨a, by omega⟩
  step as ⟨i1, e1⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at e1
  step as ⟨i2, e2⟩
  refine spec_mono (resize_spec o3 i2 (by omega)) fun r hr => ⟨by simp [hr]; omega, ?_⟩
  have e : bytes o3.val = bytes out.val ++ [1, 136] ++ (encodeString (bytes first.val) ++ (second.map fun s => encodeString (bytes s.val)).getD []) := by
    rw [g3, g2, g1, bytes_append]; simp only [List.append_assoc]; rfl
  rw [hr, bytes_append, bytes_zeros, ← Encode.bytepad_eq _ _ (by simpa using h), ← e, bytes_length]
  congr 2; omega
theorem room_spec (x : Slice (Slice U8)) (hx : ∀ p ∈ x.val, p.val.length < 2 ^ 24) (n : ℕ) (hn : n ≤ 8) :
    ∀ i : Usize, i.val + n = x.val.length → zq.many.room x i ⦃ r => r.val ≤ n * 2 ^ 25 ⦄ := by
  have big := usize_big
  induction n with
  | zero => intro i hi; rw [zq.many.room, if_neg (by scalar_tac)]; simp
  | succ n ih =>
    intro i hi
    have hlt : i.val < x.val.length := by omega
    rw [zq.many.room, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    have := hx s (hs ▸ List.getElem_mem hlt)
    step as ⟨i2, e2⟩
    step as ⟨j, hj⟩
    step with ih (by omega) j (by omega) as ⟨i4, e4⟩
    simp only [Slice.len_val, Slice.length] at e2
    step as ⟨r, hr⟩
    omega
theorem strings_spec (x : Slice (Slice U8)) (hx : ∀ p ∈ x.val, p.val.length < 2 ^ 24) (n : ℕ) :
    ∀ (out : alloc.vec.Vec U8) (i : Usize), i.val + n = x.val.length → out.val.length + n * 2 ^ 25 < 2 ^ 30 →
      zq.many.strings out x i ⦃ r => bytes r.val = bytes out.val ++ strings ((parts x.val).drop i.val) ∧ r.val.length ≤ out.val.length + n * 2 ^ 25 ⦄ := by
  induction n with
  | zero =>
    intro out i hi _
    rw [zq.many.strings, if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simp [strings]
  | succ n ih =>
    intro out i hi ho
    have hlt : i.val < x.val.length := by omega
    rw [zq.many.strings, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    have := hx s (hs ▸ List.getElem_mem hlt)
    step with string_spec out s (by omega) (by omega) as ⟨o1, g1, l1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih o1 j (by omega) (by omega)) fun z ⟨hz, lz⟩ => ⟨?_, by omega⟩
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt), hz, g1]
    simp [parts, strings, hs, hj]

/-- The suffix, zeros and the last bit give the padded input. -/
theorem pad_eq (v : List U8) (M : Bytes) (h : bytes v = M ++ [4]) (n : ℕ) (hn : n = 136 * ((v.length + 136 - 1) / 136))
    (w : List U8) (hw : w = v ++ List.replicate (n - v.length) 0#u8) (p : n - 1 < w.length) :
    bytes (w.set (n - 1) (w[n - 1] ^^^ 128#u8)) = pad 136 4 M := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u ++ [4#u8] := ⟨unbytes M, bytes_injective (by rw [h]; simp; rfl)⟩
  obtain rfl : M = bytes u := by rw [bytes_append] at h; exact (List.append_inj_left' h rfl).symm
  simp only [List.length_append, List.length_singleton] at hn hw
  rw [pad]
  simp only [bytes_length]
  split_ifs with c
  · have : n - 1 = u.length := by omega
    subst hw
    simp only [show n - (u.length + 1) = 0 by omega, List.replicate_zero, List.append_nil, this]
    simp; decide
  · obtain ⟨k, hk⟩ : ∃ k, n - (u.length + 1) = k + 1 := ⟨n - (u.length + 1) - 1, by omega⟩
    have e : w = (u ++ 4#u8 :: List.replicate k 0#u8) ++ [0#u8] := by rw [hw, hk, List.replicate_succ']; simp
    have : n - 1 = (u ++ 4#u8 :: List.replicate k 0#u8).length := by simp; omega
    clear hw
    subst e
    simp only [this, show 136 - u.length % 136 - 2 = k by omega]
    rw [List.getElem_append_right le_rfl, List.set_append_right _ _ le_rfl]
    simp [bytes_zeros]; decide

theorem ended_spec (out : alloc.vec.Vec U8) (k : Bool) (h : out.val.length < 2 ^ 31) :
    zq.many.ended out k ⦃ r => bytes r.val = (bytes out.val ++ if k then [0, 1] else []) ++ [4] ∧ r.val.length ≤ out.val.length + 3 ⦄ := by
  unfold zq.many.ended
  have big := usize_big
  cases k
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    step as ⟨r, hr⟩
    exact ⟨by rw [hr]; simp; rfl, by simp [hr]⟩
  · simp only [if_true, lift, bind_tc_ok]
    step with extend_spec out (Array.make 2#usize [0#u8, 1#u8]).to_slice (by simp; omega) as ⟨o, ho⟩
    have : o.val.length = out.val.length + 2 := by simp [ho]
    step as ⟨r, hr⟩
    exact ⟨by rw [hr, ho, bytes_append, bytes_append]; rfl, by simp [hr]; omega⟩
/-- From the head on: the strings, the end of the input, the padding and the blocks. -/
theorem tail_spec (v : alloc.vec.Vec U8) (k : Bool) (first : Slice U8) (x : Slice (Slice U8)) (hv : v.val.length < 2 ^ 13)
    (h1 : first.val.length < 2 ^ 24) (hx : Parts 24 x) :
    (do let v6 ← zq.many.string v first
        let v8 ← zq.many.strings v6 x 0#usize
        let v10 ← zq.many.ended v8 k
        let blocks ← core.num.Usize.div_ceil v10.len 136#usize
        let i7 ← 136#usize * blocks
        let v13 ← alloc.vec.Vec.resize core.clone.CloneU8 v10 i7 0#u8
        let i8 ← 136#usize * blocks
        let i9 ← i8 - 1#usize
        let (i10, back) ← v13.index_mut_usize i9
        zq.many.Start.after (back (i10 ^^^ 128#u8)).deref) ⦃ r =>
      IsStart r (spongeP 136 24 4 (bytes v.val ++ strings (bytes first.val :: parts x.val) ++ if k then [0, 1] else [])) ⦄ := by
  have big := usize_big
  have n8 : x.val.length ≤ 8 := hx.1
  step with string_spec v first (by omega) (by omega) as ⟨v6, g6, l6⟩
  step with strings_spec x hx.2 x.val.length v6 0#usize (by simp) (by omega) as ⟨v8, g8, l8⟩
  step with ended_spec v8 k (by omega) as ⟨v10, g10, l10⟩
  have p10 : 0 < v10.val.length := by rw [← bytes_length, g10]; simp
  step as ⟨n, hn⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn
  step as ⟨i7, h7⟩
  step with resize_spec v10 i7 (by omega) as ⟨v13, g13⟩
  have l13 : v13.val.length = i7.val := by rw [g13]; simp; omega
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨u, back, hu, hb⟩
  have e9 : i9.val = i7.val - 1 := by omega
  have e : bytes (back (u ^^^ 128#u8)).deref.val = pad 136 4 (bytes v8.val ++ if k then [0, 1] else []) := by
    rw [← pad_eq v10.val _ g10 i7.val (by omega) v13.val g13 (by omega), deref_val, hb, hu]
    simp [e9]
  have l : (back (u ^^^ 128#u8)).deref.val.length = i7.val := by rw [deref_val, hb]; simpa using l13
  refine spec_mono (after_spec _ (by omega) (by omega)) fun r hr j => ?_
  rw [Function.iterate_succ_apply, hr, e, g8, g6, spongeP]
  simp [strings]

theorem head_spec {s l} (key : Option (Array U8 32#usize)) (first : Slice U8) (x : Slice (Slice U8)) (hs : Spells s l)
    (h1 : first.val.length < 2 ^ 24) (hx : Parts 24 x) : zq.many.Start.new key s first x ⦃ r => IsStart r (spongeP 136 24 4
      ((key.elim (cshakeHead [] (label l)) fun k => kmacHead (bytes k.val) (label l)) ++ strings (bytes first.val :: parts x.val) ++
        if key.isSome then [0, 1] else [])) ⦄ := by
  unfold zq.many.Start.new
  have big := usize_big
  have ls : (show Slice U8 from s).val.length < 2 ^ 10 := by rw [← bytes_length, hs.1]; exact hs.2.2
  simp only [core.str.Str.len, core.str.Str.as_bytes, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step with room_spec x hx.2 x.val.length hx.1 0#usize (by simp) as ⟨i5, hi5⟩
  have n8 : x.val.length ≤ 8 := hx.1
  step as ⟨room, hroom⟩
  cases key with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, zq.many.keyed, bind_tc_ok]
    refine spec_bind (Pₘ := (· = s)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    step with padded_spec (alloc.vec.Vec.with_capacity U8 room) (Std.Array.empty U8).to_slice (some _) (by simp) (by simp) (by simp)
      (fun _ e => by cases e; exact ls) as ⟨v, lv, gv⟩
    refine spec_mono (tail_spec v false first x (by simp at lv; omega) h1 hx) fun r hr => ?_
    rw [gv] at hr
    simpa [cshakeHead, ← hs.1, Std.Array.empty] using hr
  | some k =>
    simp only [Option.isSome_some, if_true, zq.many.keyed, lift, bind_tc_ok]
    refine spec_bind (Pₘ := (· = s)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    step with padded_spec (alloc.vec.Vec.with_capacity U8 room) (Array.make 4#usize [75#u8, 77#u8, 65#u8, 67#u8]).to_slice (some _) (by simp) (by simp) (by simp)
      (fun _ e => by cases e; exact ls) as ⟨v, lv, gv⟩
    simp only [with_capacity_val, List.length_nil, bytes_nil, List.nil_append, Option.map_some, Option.getD_some] at lv gv
    step with padded_spec v k.to_slice none (by rw [← bytes_length, gv]; exact Encode.bytepad_length _) (by omega) (by simp) (by simp) as ⟨w, lw, gw⟩
    refine spec_mono (tail_spec w true first x (by omega) h1 hx) fun r hr => ?_
    rw [gw, gv] at hr
    simp only [Option.map_none, Option.getD_none, List.append_nil, to_slice_val] at hr
    rw [Option.elim_some, kmacHead, cshakeHead, ← hs.1]
    exact hr

end Refine.GlazeLasting.Many
