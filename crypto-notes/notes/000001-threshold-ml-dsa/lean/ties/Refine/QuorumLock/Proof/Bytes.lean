import Refine.QuorumLock.Proof.Basics
/-! # Elements, votes and shares as bytes -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
open quorum_lock.vote (Vote)
open quorum_lock.share (Share)
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec

theorem le_add (m n x : ℕ) : le (m + n) x = le m x ++ le n (x / 256 ^ m) := by
  induction m generalizing x with
  | zero => simp [le]
  | succ m ih => rw [Nat.add_right_comm, le_succ, le_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ', List.cons_append]
theorem le_number (x : Common.Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    ext; simp only [Fin.val_ofNat]; omega
theorem le_mod (n x : ℕ) : le n (x % 256 ^ n) = le n x := by
  have := le_number (le n x)
  rwa [le_length, number_le] at this
theorem number_append (a b : Common.Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  induction a with
  | nil => simp [number]
  | cons x a ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, pow_succ']; ring
theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv

/-- The number that an element is written as. -/
def num (a : Elem) : ℕ := ∑ k ∈ range 9, a.val[k]!.val * 2 ^ (23 * k)
/-- What any 26 bytes read as. -/
def Limbs (a : Elem) : Prop := (∀ k < 8, a.val[k]!.val < 2 ^ 23) ∧ a.val[8]!.val < 2 ^ 24
theorem Reduced.limbs {a : Elem} (h : Reduced a) : Limbs a :=
  ⟨fun k hk => (h k (by omega)).trans (by norm_num), (h 8 (by omega)).trans (by norm_num)⟩
theorem num_eq (a : Elem) : num a = a.val[0]!.val + a.val[1]!.val * 2 ^ 23 + a.val[2]!.val * 2 ^ 46 + a.val[3]!.val * 2 ^ 69 +
    a.val[4]!.val * 2 ^ 92 + a.val[5]!.val * 2 ^ 115 + a.val[6]!.val * 2 ^ 138 + a.val[7]!.val * 2 ^ 161 +
    a.val[8]!.val * 2 ^ 184 := by
  simp only [num, sum_range_succ, range_zero, sum_empty]; omega
theorem Limbs.all {a : Elem} (h : Limbs a) : a.val[0]!.val < 2 ^ 23 ∧ a.val[1]!.val < 2 ^ 23 ∧ a.val[2]!.val < 2 ^ 23 ∧
    a.val[3]!.val < 2 ^ 23 ∧ a.val[4]!.val < 2 ^ 23 ∧ a.val[5]!.val < 2 ^ 23 ∧ a.val[6]!.val < 2 ^ 23 ∧
    a.val[7]!.val < 2 ^ 23 ∧ a.val[8]!.val < 2 ^ 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.2⟩ <;> exact h.1 _ (by norm_num)
theorem elem_ext {a b : Elem} (h : ∀ k < 9, a.val[k]!.val = b.val[k]!.val) : a = b := by
  apply Std.Array.ext
  refine List.ext_getElem (a.property.trans b.property.symm) fun k h1 h2 => UScalar.eq_of_val_eq ?_
  have := h k (by simpa using h1)
  rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at this
theorem le_num_inj {a b : Elem} (ha : Limbs a) (hb : Limbs b) (h : le 26 (num a) = le 26 (num b)) : a = b := by
  have e := congrArg number h
  have := ha.all; have := hb.all
  rw [number_le, number_le, num_eq, num_eq] at e
  refine elem_ext fun k hk => ?_
  interval_cases k <;> omega

theorem elemBytes_cons (a : Elem) (l : List Elem) : elemBytes (a :: l) = le 26 (num a) ++ elemBytes l := rfl
theorem elemBytes_append (l m : List Elem) : elemBytes (l ++ m) = elemBytes l ++ elemBytes m := by simp [elemBytes]
theorem elemBytes_length (l : List Elem) : (elemBytes l).length = 26 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [elemBytes_cons, List.length_append, ih, le_length, List.length_cons]; omega
theorem elemBytes_inj : ∀ {l m : List Elem}, (∀ a ∈ l, Limbs a) → (∀ a ∈ m, Limbs a) → elemBytes l = elemBytes m → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simpa [elemBytes_length] using congrArg List.length h
  | a :: l, b :: m, hl, hm, h => by
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [le_num_inj (hl a (by simp)) (hm b (by simp)) h1,
      elemBytes_inj (fun x hx => hl x (by simp [hx])) (fun x hx => hm x (by simp [hx])) h2]

theorem cast128 (x : U32) : (UScalar.cast .U128 x).val = x.val := by simp
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]

set_option maxHeartbeats 1000000 in
@[step] theorem encode_spec (a : Elem) (out : alloc.vec.Vec U8) (ha : Reduced a) (h : out.val.length + 26 ≤ Usize.max) :
    field.encode a out ⦃ r => bytes r.val = bytes out.val ++ le 26 (num a) ⦄ := by
  unfold field.encode
  have := ha.limbs.all
  step*
  · simp [s_post]; omega
  · simp
  · simp [out1_post, s_post, s1_post1]; omega
  · obtain ⟨e1, e2⟩ : low1.val = num a % 256 ^ 16 ∧ high.val = num a / 256 ^ 16 := by
      simp only [i1_post, i3_post, i7_post, i11_post, i14_post, i19_post, i23_post, i25_post, i29_post, i33_post, cast128,
        size128, Nat.shiftLeft_eq] at i4_post i5_post i8_post i12_post i15_post i20_post i26_post i27_post i30_post i34_post
      rw [i21_post, ← i17_post] at i22_post
      rw [num_eq]
      rw [← i_post, ← i2_post, ← i6_post, ← i10_post, ← i13_post, ← i17_post, ← i24_post, ← i28_post, ← i32_post] at this ⊢
      omega
    have b1 : bytes a1.val = le 16 low1.val := a1_post ▸ toLE_bytes 16 low1.bv
    have b2 : bytes a2.val = le 16 high.val := a2_post ▸ toLE_bytes 16 high.bv
    rw [r_post, out1_post, s_post, s1_post, bytes_append, bytes_append, le_add 16 10, ← e2, ← le_mod 16, ← e1, ← b1,
      List.append_assoc]
    simp only [Array.val_to_slice, List.slice, List.drop_zero, bytes_take, b2]
    rw [le_add 10 6]; simp

theorem bits_spec (x : U128) (k : U32) (hk : k.val < 128) : field.bits x k ⦃ r => r.val = x.val / 2 ^ k.val % 2 ^ 23 ⦄ := by
  unfold field.bits
  step as ⟨a, ha, _⟩
  step as ⟨b, hb, _⟩
  have : b.val = 2 ^ 23 := by rw [hb]; simp [U128.size, U128.numBits]
  step as ⟨c, hc⟩
  rw [this, ha, Nat.shiftRight_eq_div_pow] at hc
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega), hc]
attribute [local step] bits_spec

theorem read_spec (y : Slice U8) (z : Usize) (h : z.val + 26 ≤ y.val.length) :
    field.read y z ⦃ a => Limbs a ∧ le 26 (num a) = bytes ((y.val.drop z.val).take 26) ⦄ := by
  unfold field.read
  step*
  · simp only [i4_post, i6_post, UScalar.cast_val_eq, UScalarTy.numBits, Nat.shiftRight_eq_div_pow] at i3_post i7_post ⊢
    scalar_tac
  · have l1 : s1.val.length = 16 := by have := s1_post1; scalar_tac
    have l4 : s4.val.length = 10 := by have := s4_post1; scalar_tac
    have e1 : low2.val = number (bytes s1.val) := by
      rw [← fromLE_toNat, show low2.val = low2.bv.toNat from rfl, low2_post, BitVec.toNat_cast, to_slice_mut_back_post, s2_post,
        Array.from_slice_val _ _ l1]
    have e2 : high2.val = number (bytes s4.val) := by
      rw [← number_zeros _ 6, show high2.val = high2.bv.toNat from rfl, high2_post, BitVec.toNat_cast, fromLE_toNat, s3_post2,
        s5_post]
      congr 1
      simp [List.setSlice!, l4, bytes, Array.repeat]
      rw [List.take_of_length_le (by simp [l4])]
      rfl
    have b1 := number_lt (bytes s1.val)
    have b2 := number_lt (bytes s4.val)
    rw [bytes_length, l1, ← e1] at b1
    rw [bytes_length, l4, ← e2] at b2
    simp only [i4_post, i6_post, UScalar.cast_val_eq, UScalarTy.numBits, Nat.shiftRight_eq_div_pow] at i3_post i7_post middle_post i10_post
    have e3 : i11.val = i10.val % 2 ^ 32 := by rw [i11_post, UScalar.cast_val_eq]; rfl
    refine ⟨⟨fun k hk => ?_, ?_⟩, ?_⟩
    · interval_cases k <;> simp <;> omega
    · simp; omega
    · have e : (y.val.drop z.val).take 26 = s1.val ++ s4.val := by
        rw [s1_post, s4_post, i_post, i1_post, i2_post, List.slice, List.slice, List.take_add (i := 16) (j := 10), List.drop_drop]
        congr 2 <;> omega
      have := le_number (bytes (s1.val ++ s4.val))
      rw [bytes_length, List.length_append, l1, l4, bytes_append, number_append, ← e1, ← e2, bytes_length, l1] at this
      rw [e, bytes_append, ← this, num_eq]
      congr 1
      simp
      omega
attribute [local step] read_spec

theorem over_spec (a : Elem) (x : U32) (ha : Limbs a) :
    field.decode_loop0_loop0 ⟨0#usize, 9#usize⟩ x a ⦃ r => r.val = 0 ↔ x.val = 0 ∧ Reduced a ⦄ := by
  unfold field.decode_loop0_loop0
  refine index_loop _ (fun k (r : U32) => r.val = 0 ↔ x.val = 0 ∧ ∀ j < k, a.val[j]!.val < 8380417) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' y hk e h
    simp only [field.decode_loop0_loop0.body, e, bind_tc_ok, mldsa.ring.Q]
    have hb : a.val[k.val]!.val < 2 ^ 24 := by
      rcases (show k.val < 8 ∨ k.val = 8 by scalar_tac) with c | c
      · exact (ha.1 _ c).trans (by norm_num)
      · rw [c]; exact ha.2
    step*
    refine ⟨_, rfl, ?_⟩
    have := Scalar.top_of_sub (x := i) (y := i1) (k := 31) rfl (by scalar_tac) (by scalar_tac)
    rw [over1_post, UScalar.val_or, Nat.or_eq_zero_iff, h, i3_post, i2_post, core.num.U32.wrapping_sub, this, Nat.forall_lt_succ_right,
      and_assoc, ← i1_post]
    split <;> simp <;> scalar_tac
  · intro it it' y e h
    simp only [field.decode_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
attribute [local step] over_spec

@[step] theorem decode_spec (b : Slice U8) (i count : Usize) (h : i.val + 26 * count.val ≤ b.val.length) :
    field.decode b i count ⦃ o => ∀ l, o.map (·.val) = some l ↔
      AllReduced l count.val ∧ elemBytes l = bytes ((b.val.drop i.val).take (26 * count.val)) ⦄ := by
  unfold field.decode field.decode_loop0
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Elem × U32) => s.1.val.length = k ∧ (∀ a ∈ s.1.val, Limbs a) ∧
    elemBytes s.1.val = bytes ((b.val.drop i.val).take (26 * k)) ∧ (s.2.val = 0 ↔ ∀ a ∈ s.1.val, Reduced a))
    (fun s : alloc.vec.Vec Elem × U32 => s.1.val.length = count.val ∧ (∀ a ∈ s.1.val, Limbs a) ∧
    elemBytes s.1.val = bytes ((b.val.drop i.val).take (26 * count.val)) ∧ (s.2.val = 0 ↔ ∀ a ∈ s.1.val, Reduced a))
    _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, elemBytes]) ?_ ?_) ?_
  · rintro k it it' ⟨v, x⟩ hk e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [field.decode_loop0.body, e, bind_tc_ok, field.BYTES]
    step*
    refine ⟨_, rfl, by simp [out1_post, h1], ?_, ?_, ?_⟩ <;> dsimp only <;> rw [out1_post]
    · simp only [List.mem_append, List.mem_singleton]
      rintro _ (c | rfl)
      exacts [h2 _ c, a_post]
    · rw [elemBytes_append, h3, elemBytes_cons, a_post1, Nat.mul_succ, List.take_add, bytes_append, List.drop_drop, i1_post, i_post]
      simp [elemBytes]
    · rw [over1_post, h4]; simp [or_imp, forall_and]
  · rintro it it' ⟨v, x⟩ e h
    simp only [field.decode_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨v, x⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    step as ⟨y, hy⟩
    rw [hy]
    split
    · refine spec_bind (wipe_spec v) fun _ _ => (spec_ok _).2 fun l =>
        ⟨by simp, fun ⟨⟨_, c⟩, d⟩ => absurd (h4.2 ?_) (by scalar_tac)⟩
      rwa [elemBytes_inj h2 (fun a ha => (c a ha).limbs) (h3.trans d.symm)]
    · have hx : x.val = 0 := by simpa using ‹¬ (x != 0#u32) = true›
      refine (spec_ok _).2 fun l => ?_
      rw [Option.map_some, Option.some_inj]
      refine ⟨?_, fun ⟨⟨_, c⟩, d⟩ => elemBytes_inj h2 (fun a ha => (c a ha).limbs) (h3.trans d.symm)⟩
      rintro rfl
      exact ⟨⟨h1, h4.1 (by scalar_tac)⟩, h3⟩

@[step] theorem encode_loop_spec (v : alloc.vec.Vec Elem) (out : alloc.vec.Vec U8) (hv : ∀ a ∈ v.val, Reduced a)
    (h : out.val.length + 26 * v.val.length ≤ Usize.max) :
    vote.Vote.encode_loop ⟨0#usize, v.len⟩ v out ⦃ r => bytes r.val = bytes out.val ++ elemBytes v.val ⦄ := by
  unfold vote.Vote.encode_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ elemBytes (v.val.take k)) _ _ _ _
    (by simp) (by simp [elemBytes]) ?_ ?_
  · intro k it it' r hk e hr
    simp only [vote.Vote.encode_loop.body, e, bind_tc_ok]
    have hk' : k.val < v.val.length := by simpa using hk
    have := congrArg List.length hr
    rw [List.length_append, elemBytes_length, bytes_length, bytes_length, List.length_take] at this
    step as ⟨a, ha⟩
    have := hv _ (get_mem hk')
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, hr, ha, List.take_add_one, elemBytes_append, getElem!_pos v.val k.val hk', List.getElem?_eq_getElem hk', List.append_assoc]
    simp [elemBytes, num]
  · intro it it' r e hr
    simp only [vote.Vote.encode_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hr⟩

theorem vote_encode_spec {p : Params} (hp : Valid p) (v : Vote) (h1 : AllReduced v.row.val (p.f.val + 1))
    (h2 : v.tags.val.length = p.tag.val * p.n.val) (h3 : v.ciphertext.val.length = p.payload.val) :
    v.encode ⦃ b => Sent p b.val v ⦄ := by
  unfold vote.Vote.encode
  have := hp.f_lt; have := hp.most; have := hp.payload; have := h1.1; have := h1.2
  have : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul hp.tag hp.most
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  step as ⟨s1, hs1⟩
  have l0 : o.val.length = 16 := by simp [ho, hs]
  have l1 : s1.val.length = 24 := by simp [hs1]
  step as ⟨o1, ho1⟩
  have l2 : o1.val.length = 40 := by simp [ho1, l0, l1]
  step as ⟨o2, ho2⟩
  have l3 := congrArg List.length ho2
  rw [List.length_append, elemBytes_length, bytes_length, bytes_length] at l3
  step as ⟨o3, ho3⟩
  · simp [alloc.vec.Vec.deref]; scalar_tac
  step as ⟨o4, ho4⟩
  · simp [alloc.vec.Vec.deref, ho3]; scalar_tac
  refine ⟨h1, h2, h3, ?_⟩
  simp [ho4, ho3, ho2, ho1, ho, hs, hs1, alloc.vec.Vec.deref]

theorem Sent.length {p : Params} {b v} (h : Sent p b v) :
    b.length = 40 + 26 * (p.f.val + 1) + p.tag.val * p.n.val + p.payload.val := by
  have := congrArg List.length h.2.2.2
  simp [elemBytes_length, h.1.1, h.2.1, h.2.2.1] at this
  omega

theorem Sent.unique {p : Params} {b v w} (h : Sent p b v) (h' : Sent p b w) : v = w := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  obtain ⟨e, e5⟩ := List.append_inj' (a4.symm.trans b4) (by simp [a3, b3])
  obtain ⟨e, e4⟩ := List.append_inj' e (by simp [a2, b2])
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp [elemBytes_length, a1.1, b1.1])
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  have e3 := elemBytes_inj (fun a ha => (a1.2 a ha).limbs) (fun a ha => (b1.2 a ha).limbs) e3
  cases v; cases w
  congr 1
  exacts [Std.Array.ext _ _ (bytes_injective e1), Std.Array.ext _ _ (bytes_injective e2), alloc.vec.Vec.ext _ _ e3,
    alloc.vec.Vec.ext _ _ (bytes_injective e4), alloc.vec.Vec.ext _ _ (bytes_injective e5)]

theorem five (b : List U8) (m t : ℕ) : b = b.take 16 ++ List.slice 16 40 b ++ (b.drop 40).take m ++
    List.slice (40 + m) (40 + m + t) b ++ b.drop (40 + m + t) := by
  simp only [List.slice, List.append_assoc, Nat.add_sub_cancel_left]
  rw [← List.drop_drop (i := t), List.take_append_drop, ← List.drop_drop (i := m), List.take_append_drop,
    show 40 = 16 + 24 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

@[step] theorem vote_decode_spec (p : Params) (b : Slice U8) (hp : Valid p) :
    Vote.decode p b ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧ ∀ v, Sent p b.val v ↔ r = .Ok v ⦄ := by
  unfold vote.Vote.decode field.BYTES
  have := hp.f_lt; have := hp.most; have := hp.payload
  have : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul hp.tag hp.most
  step as ⟨n, hn⟩
  split
  · simp only [spec_ok]
    exact ⟨by simp, fun v => ⟨fun h => absurd h.length (by scalar_tac), by simp⟩⟩
  have hl : b.val.length = n.val := by scalar_tac
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  have cut := congrArg bytes (five b.val (26 * w.val) (p.tag.val * p.n.val))
  simp only [bytes_append] at cut
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨by simp, fun v => ⟨fun ⟨a1, a2, a3, a4⟩ => absurd ((ho v.row.val).2 ⟨hw ▸ a1, ?_⟩) (by simp), by simp⟩⟩
    obtain ⟨e, -⟩ := List.append_inj' (a4.symm.trans cut) (by simp [a3]; omega)
    obtain ⟨e, -⟩ := List.append_inj' e (by simp [a2, List.slice]; omega)
    exact (List.append_inj' e (by simp [elemBytes_length, a1.1]; omega)).2
  | some row =>
    obtain ⟨r1, r2⟩ := (ho row.val).1 rfl
    step*
    have l1 : s1.val.length = 16 := by have := s1_post1; scalar_tac
    have l4 : s4.val.length = 24 := by have := s4_post1; scalar_tac
    have sent : Sent p b.val ⟨to_slice_mut_back s2, to_slice_mut_back1 s5, row, v, v1⟩ := by
      refine ⟨hw ▸ r1, by rw [v_post]; have := s6_post1; scalar_tac, by rw [v1_post]; have := s7_post1; scalar_tac, ?_⟩
      rw [to_slice_mut_back_post, to_slice_mut_back1_post, s2_post, s5_post]
      dsimp only
      rw [Array.from_slice_val _ _ l1, Array.from_slice_val _ _ l4, r2, v_post, v1_post, s1_post, s4_post, s6_post, s7_post,
        cipher_at_post, tags_at_post, i5_post, i4_post, i3_post, ← hw]
      simpa [List.slice] using cut
    exact ⟨by simp, fun v' => ⟨fun h => by rw [sent.unique h], fun h => by cases h; exact sent⟩⟩

theorem lists_exist' : ListsExist := fun p sent _ => by
  classical
  refine ⟨fun i => if h : ∃ b v, sent[i.val]? = some b ∧ Sent p b.val v then some h.choose_spec.choose else none,
    fun i b hb v => ?_⟩
  dsimp only
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
    have h3 : Sent p b.val h.choose_spec.choose := Option.some_inj.1 (hb.symm.trans h1) ▸ h2
    rw [Option.some_inj]
    exact ⟨fun c => h3.unique c, fun c => c ▸ h3⟩
  · rename_i h
    exact ⟨fun c => absurd ⟨b, v, hb, c⟩ h, by simp⟩

end Refine.QuorumLock
