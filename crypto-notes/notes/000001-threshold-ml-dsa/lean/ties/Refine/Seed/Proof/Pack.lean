import Refine.Seed.Proof.Arith
import Rust.Std.Spec

/-! # Packing at 12 bits, and the named seed -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Rust Result ControlFlow

/-! ## Lists -/

theorem pack12_length : ∀ l : List ℕ, (pack12 l).length = packedLen l.length
  | [] => rfl
  | [_] => by simp [pack12, packedLen]
  | _ :: _ :: l => by
    have := pack12_length l
    simp only [pack12, packedLen, List.length_cons] at this ⊢
    omega

theorem pack12_append : ∀ (l m : List ℕ), l.length % 2 = 0 → pack12 (l ++ m) = pack12 l ++ pack12 m
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: l, m, h => by
    have := pack12_append l m (by simp only [List.length_cons] at h; omega)
    simp only [List.cons_append, pack12, this]

/-- The two candidates that the three bytes from place 3 i on hold. -/
def pairAt (b : List ℕ) (i : ℕ) : List ℕ :=
  [b.getD (3 * i) 0 + b.getD (3 * i + 1) 0 % 16 * 256, b.getD (3 * i + 1) 0 / 16 + b.getD (3 * i + 2) 0 * 16]

theorem cands_eq (b : List ℕ) (n : ℕ) : cands b n = (List.range (n / 2)).flatMap (pairAt b) ++
    if n % 2 = 1 then [b.getD (b.length - 2) 0 + b.getD (b.length - 1) 0 * 256] else [] := rfl

/-- Three bytes more at the front give two candidates more. -/
theorem cands_cons (x y z : ℕ) (b : List ℕ) (n : ℕ) (h : b.length = packedLen n) :
    cands (x :: y :: z :: b) (n + 2) = (x + y % 16 * 256) :: (y / 16 + z * 16) :: cands b n := by
  have e : ∀ i, pairAt (x :: y :: z :: b) (i + 1) = pairAt b i := fun i => by
    simp [pairAt, Nat.mul_add]
  rw [cands_eq, cands_eq, show (n + 2) / 2 = n / 2 + 1 by omega, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, show (n + 2) % 2 = n % 2 by omega]
  have e0 : pairAt (x :: y :: z :: b) 0 = [x + y % 16 * 256, y / 16 + z * 16] := by simp [pairAt]
  simp only [Nat.succ_eq_add_one, e, e0]
  split_ifs with c
  · have h2 : 2 ≤ b.length := by unfold packedLen at h; omega
    obtain ⟨k, hk⟩ : ∃ k, b.length = k + 2 := ⟨b.length - 2, by omega⟩
    simp [hk]
  · simp

theorem cands_length (b : List ℕ) (n : ℕ) : (cands b n).length = n := by
  rw [cands_eq, List.length_append, List.length_flatMap]
  have : ((List.range (n / 2)).map fun i => (pairAt b i).length).sum = 2 * (n / 2) := by
    simp [pairAt, Nat.mul_comm]
  rw [this]
  split_ifs <;> simp <;> omega

/-- Reading the bytes of values below 4096 gives the values back. -/
theorem cands_pack12 : ∀ v : List ℕ, (∀ x ∈ v, x < 4096) → cands (pack12 v) v.length = v
  | [], _ => rfl
  | [a], h => by
    have := h a (by simp)
    simp [cands, pack12]; omega
  | a :: b :: l, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have ih := cands_pack12 l fun x hx => h x (by simp [hx])
    rw [pack12, List.length_cons, List.length_cons, cands_cons _ _ _ _ _ (pack12_length l), ih]
    congr 1
    · omega
    · congr 1; omega

/-- The round trip: values below 3329 come back from their bytes. -/
theorem unpack12_pack12 (v : List ℕ) (h : ∀ x ∈ v, x < 3329) : unpack12 (pack12 v) v.length = some v := by
  have e := cands_pack12 v fun x hx => (h x hx).trans (by norm_num)
  rw [unpack12, e, if_pos ⟨pack12_length v, h⟩]

theorem pack12_cands : ∀ (n : ℕ) (b : List ℕ), (∀ x ∈ b, x < 256) → b.length = packedLen n →
    pack12 (cands b n) = b
  | 0, b, _, h => by
    obtain rfl : b = [] := List.eq_nil_of_length_eq_zero h
    rfl
  | 1, b, hb, h => by
    match b, h with
    | [x, y], _ =>
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      simp [cands, pack12]; omega
  | n + 2, b, hb, h => by
    match b, h with
    | x :: y :: z :: b, h =>
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      have hz := hb z (by simp)
      have hl : b.length = packedLen n := by
        simp only [packedLen, List.length_cons] at h ⊢; omega
      rw [cands_cons _ _ _ _ _ hl, pack12, pack12_cands n b (fun w hw => hb w (by simp [hw])) hl]
      congr 1
      · omega
      · congr 1
        · omega
        · congr 1; omega
    | [], h => simp only [packedLen, List.length_nil] at h; omega
    | [_], h => simp only [packedLen, List.length_cons, List.length_nil] at h; omega
    | [_, _], h => simp only [packedLen, List.length_cons, List.length_nil] at h; omega

/-- The other way: bytes that unpack are the packing of their values, which number n and lie below 3329. -/
theorem unpack12_some {b v : List ℕ} {n : ℕ} (hb : ∀ x ∈ b, x < 256) (h : unpack12 b n = some v) :
    pack12 v = b ∧ v.length = n ∧ ∀ x ∈ v, x < 3329 := by
  unfold unpack12 at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  exact ⟨pack12_cands n b hb c.1, cands_length b n, c.2⟩

/-! ## The calls -/

@[step] theorem packed_len_spec (n : Usize) (h : packedLen n.val ≤ Usize.max) :
    field.packed_len n ⦃ r => r.val = packedLen n.val ⦄ := by
  unfold field.packed_len
  unfold packedLen at h ⊢
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  scalar_tac

@[step] theorem first_spec (n : Usize) : field.first n ⦃ r => r.val.map (·.val) = List.range n.val ⦄ := by
  unfold field.first field.first_loop
  refine index_loop _ (fun k r => r.val.map (·.val) = List.range k) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e h
    unfold field.first_loop.body
    simp only [e, bind_tc_ok]
    have hl : r.val.length = i.val := by simpa using congrArg List.length h
    step as ⟨r1, h1⟩
    exact ⟨_, rfl, by rw [h1, List.map_append, h, List.range_succ]; rfl⟩
  · rintro it it' r e h
    unfold field.first_loop.body
    simp only [e, bind_tc_ok]
    step*

theorem nats_length {ty : UScalarTy} (l : List (UScalar ty)) : (nats l).length = l.length := by simp [nats]
theorem nats_concat {ty : UScalarTy} (l : List (UScalar ty)) (x : UScalar ty) : nats (l ++ [x]) = nats l ++ [x.val] := by
  simp [nats]
theorem cast8 (x : U16) : (UScalar.cast .U8 x).val = x.val % 256 := by simp
theorem cast16 (x : U8) : (UScalar.cast .U16 x).val = x.val := by scalar_tac

theorem pack_loop_spec (v : Slice U16) (out : alloc.vec.Vec U8) (k : Usize) (hk : k.val = v.length / 2)
    (hv : ∀ x ∈ v.val, x.val < 4096) (ho : out.length + packedLen v.length ≤ Usize.max) :
    field.pack_loop ⟨0#usize, k⟩ v out ⦃ r =>
      nats r.val = nats out.val ++ pack12 ((nats v.val).take (2 * k.val)) ⦄ := by
  unfold field.pack_loop
  refine index_loop _ (fun j r => nats r.val = nats out.val ++ pack12 ((nats v.val).take (2 * j))) _ _ _ _ (by simp)
    (by simp [pack12]) ?_ ?_
  · rintro i it it' r hi e h
    unfold field.pack_loop.body
    simp only [e, bind_tc_ok]
    have hn : 2 * i.val + 1 < v.val.length := by scalar_tac
    have ht : ((nats v.val).take (2 * i.val)).length = 2 * i.val := by
      rw [List.length_take, nats_length]; omega
    have hl : r.val.length = out.val.length + 3 * i.val := by
      have := congrArg List.length h
      rw [List.length_append, pack12_length, ht, nats_length, nats_length, packedLen] at this
      omega
    unfold packedLen at ho
    step*
    · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    · simp only [out2_post, out1_post, List.length_append, List.length_singleton]; scalar_tac
    · refine ⟨_, rfl, ?_⟩
      have ea : a = v.val[2 * i.val] := by simp only [a_post, i1_post]
      have eb : b = v.val[2 * i.val + 1] := by simp only [b_post, i3_post, i2_post]
      have ha : a.val < 4096 := hv a (ea ▸ List.getElem_mem _)
      have hb : b.val < 4096 := hv b (eb ▸ List.getElem_mem _)
      have two : (nats v.val).take (2 * (i.val + 1)) = (nats v.val).take (2 * i.val) ++ [a.val, b.val] := by
        rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, List.take_succ_eq_append_getElem (by rwa [nats_length]),
          List.take_succ_eq_append_getElem (by rw [nats_length]; omega), ea, eb]
        simp [nats]
      have e6 : i6.val = a.val / 256 := by
        rw [i6_post, cast8, i5_post, Nat.shiftRight_eq_div_pow]; omega
      have e8 : i8.val = b.val % 16 * 2 ^ 4 := by
        rw [i8_post, cast8, i7_post, Nat.shiftLeft_eq]; simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega
      have e9 : i9.val = a.val / 256 % 16 + b.val % 16 * 16 := by
        rw [i9_post, Scalar.or_high (k := 4) (by omega) e8]; omega
      have e11 : i11.val = b.val / 16 % 256 := by
        rw [i11_post, cast8, i10_post, Nat.shiftRight_eq_div_pow]
      rw [out3_post, out2_post, out1_post, nats_concat, nats_concat, nats_concat, h, two,
        pack12_append _ _ (by omega), i4_post, cast8, e9, e11]
      simp [pack12]
  · rintro it it' r e h
    unfold field.pack_loop.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem pack_spec (v : Slice U16) (out : alloc.vec.Vec U8) (hv : ∀ x ∈ v.val, x.val < 4096)
    (ho : out.length + packedLen v.length ≤ Usize.max) :
    field.pack v out ⦃ r => nats r.val = nats out.val ++ pack12 (nats v.val) ⦄ := by
  unfold field.pack
  step as ⟨k, hk⟩
  have hk' : k.val = v.length / 2 := by scalar_tac
  apply spec_bind (pack_loop_spec v out k hk' hv ho)
  intro r h
  have ht : ((nats v.val).take (2 * k.val)).length = 2 * k.val := by
    rw [List.length_take, nats_length]; scalar_tac
  have hl : r.val.length = out.val.length + 3 * k.val := by
    have := congrArg List.length h
    rw [List.length_append, pack12_length, ht, nats_length, nats_length, packedLen] at this
    omega
  unfold packedLen at ho
  step*
  · simp only [out2_post, List.length_append, List.length_singleton]; scalar_tac
  · have h5 : i5.val = 2 * k.val := by scalar_tac
    have hn : v.val.length = 2 * k.val + 1 := by scalar_tac
    have ea : a = v.val[2 * k.val] := by simp only [a_post, h5]
    have last : nats v.val = (nats v.val).take (2 * k.val) ++ [a.val] := by
      conv_lhs => rw [← List.take_length (l := nats v.val), nats_length, hn]
      rw [List.take_succ_eq_append_getElem (by rw [nats_length]; omega), ea]
      simp [nats]
    rw [r_post, out2_post, nats_concat, nats_concat, h, i8_post, cast8, i7_post, i6_post, cast8,
      Nat.shiftRight_eq_div_pow]
    conv_rhs => rw [last, pack12_append _ _ (by omega)]
    simp [pack12]
  · rw [h, List.take_of_length_le (by rw [nats_length]; scalar_tac)]

theorem max_val (x y : U16) : (core.cmp.impls.OrdU16.max x y).val = max x.val y.val := by simp
theorem nats_getD {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  simp [nats, h]

theorem unpack_loop_spec (s : Slice U8) (out : alloc.vec.Vec U16) (k : Usize) (hk : 3 * k.val ≤ s.length)
    (ho : out.val = []) :
    field.unpack_loop ⟨0#usize, k⟩ s out 0#u16 ⦃ r =>
      nats r.1.val = (List.range k.val).flatMap (pairAt (nats s.val)) ∧ r.1.val.length = 2 * k.val ∧
        (r.2.val < 3329 ↔ ∀ x ∈ nats r.1.val, x < 3329) ⦄ := by
  unfold field.unpack_loop
  refine index_loop _ (fun j r => nats r.1.val = (List.range j).flatMap (pairAt (nats s.val)) ∧ r.1.val.length = 2 * j ∧
    (r.2.val < 3329 ↔ ∀ x ∈ nats r.1.val, x < 3329)) _ _ _ _ (by simp) (by simp [ho, nats]) ?_ ?_
  · rintro i it it' ⟨r, m⟩ hi e ⟨h, hl, hm⟩
    dsimp only at h hl hm
    unfold field.unpack_loop.body
    simp only [e, bind_tc_ok]
    step*
    have hn : 3 * i.val + 2 < s.val.length := by scalar_tac
    have ex : x.val = (nats s.val).getD (3 * i.val) 0 := by
      rw [x_post, cast16, nats_getD _ _ (by omega)]; simp only [i2_post, i1_post]
    have ey : y.val = (nats s.val).getD (3 * i.val + 1) 0 := by
      rw [y_post, cast16, nats_getD _ _ (by omega)]; simp only [i5_post, i4_post, i3_post]
    have ez : z.val = (nats s.val).getD (3 * i.val + 2) 0 := by
      rw [z_post, cast16, nats_getD _ _ hn]; simp only [i8_post, i7_post, i6_post]
    have hx : x.val < 256 := by rw [x_post, cast16]; scalar_tac
    have hy : y.val < 256 := by rw [y_post, cast16]; scalar_tac
    have hz : z.val < 256 := by rw [z_post, cast16]; scalar_tac
    have e9 : i9.val = y.val % 16 := by rw [i9_post, Scalar.and_low (k := 4) rfl]; omega
    have e10 : i10.val = y.val % 16 * 2 ^ 8 := by
      rw [i10_post, e9, Nat.shiftLeft_eq]; simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega
    have e11 : i11.val = y.val / 16 := by rw [i11_post, Nat.shiftRight_eq_div_pow]
    have e12 : i12.val = z.val * 2 ^ 4 := by
      rw [i12_post, Nat.shiftLeft_eq]; simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega
    have ea : a.val = x.val + y.val % 16 * 256 := by rw [a_post, Scalar.or_high (k := 8) hx e10]; omega
    have eb : b.val = y.val / 16 + z.val * 16 := by rw [b_post, Scalar.or_high (k := 4) (by omega) e12, e11]; omega
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [out2_post, out1_post, nats_concat, nats_concat, h, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, pairAt, ← ex, ← ey, ← ez, ea, eb, List.append_assoc]
      rfl
    · simp only [out2_post, out1_post, List.length_append, List.length_singleton]; omega
    · rw [out2_post, out1_post, nats_concat, nats_concat, largest1_post, i13_post, max_val, max_val]
      simp only [max_lt_iff, hm, List.forall_mem_append, List.forall_mem_singleton]
  · rintro it it' ⟨r, m⟩ e h
    unfold field.unpack_loop.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem unpack_spec (s : Slice U8) (n : Usize) (hn : packedLen n.val ≤ Usize.max) :
    field.unpack s n ⦃ r => r.map (fun v => nats v.val) = unpack12 (nats s.val) n.val ⦄ := by
  unfold field.unpack
  step as ⟨p, hp⟩
  split
  · rename_i c
    have : ¬ (nats s.val).length = packedLen n.val := by rw [nats_length]; scalar_tac
    simp only [spec_ok, Option.map_none]
    rw [unpack12, if_neg fun q => this q.1]
  · rename_i c
    have hs : s.val.length = packedLen n.val := by scalar_tac
    step as ⟨k, hk⟩
    have h3 : 3 * k.val ≤ s.length := by unfold packedLen at hs; scalar_tac
    apply spec_bind (unpack_loop_spec s _ k h3 (by simp [alloc.vec.Vec.with_capacity]))
    rintro ⟨r, m⟩ ⟨h, hl, hm⟩
    dsimp only at h hl hm ⊢
    step as ⟨o, ho⟩
    have tail : ∀ (r' : alloc.vec.Vec U16) (m' : U16), nats r'.val = cands (nats s.val) n.val →
        (m'.val < 3329 ↔ ∀ x ∈ nats r'.val, x < 3329) →
        (do let i4 ← lift (UScalar.cast .U32 m')
            if i4 < field.P then ok (some r') else ok none) ⦃ q =>
          q.map (fun v => nats v.val) = unpack12 (nats s.val) n.val ⦄ := by
      intro r' m' h1 h2
      have hP : field.P.val = 3329 := by simp [field.P]
      step as ⟨w, hw⟩
      have ew : w.val = m'.val := by scalar_tac
      rw [unpack12, nats_length, ← h1]
      split
      · have : m'.val < 3329 := by scalar_tac
        simp only [spec_ok, Option.map_some]
        rw [if_pos ⟨hs, h2.1 this⟩]
      · have : ¬ m'.val < 3329 := by scalar_tac
        simp only [spec_ok, Option.map_none]
        rw [if_neg fun c => this (h2.2 c.2)]
    unfold packedLen at hs hn
    split
    · rename_i one
      have odd : n.val % 2 = 1 := by rw [← ho, one]; rfl
      step as ⟨j, hj⟩
      step as ⟨x, hx⟩
      step as ⟨x', hx'⟩
      step as ⟨l, hl'⟩
      step as ⟨y, hy⟩
      step as ⟨y', hy'⟩
      step as ⟨z, hz⟩
      step as ⟨a, ha⟩
      step as ⟨m', hm'⟩
      step as ⟨r', hr'⟩
      have ej : j.val = s.val.length - 2 := by scalar_tac
      have el : l.val = s.val.length - 1 := by scalar_tac
      have ez : z.val = y.val * 2 ^ 8 := by
        have : y.val < 256 := by scalar_tac
        rw [hz, hy', cast16, Nat.shiftLeft_eq]; simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega
      have ea : a.val = x.val + y.val * 256 := by
        rw [ha, Scalar.or_high (k := 8) (by rw [hx', cast16]; scalar_tac) ez, hx', cast16]; omega
      refine tail r' m' ?_ ?_
      · rw [cands_eq, hr', nats_concat, h, hk, if_pos odd, nats_length, nats_getD _ _ (by omega),
          nats_getD _ _ (by omega), ea]
        simp only [hx, hy, ej, el]
      · rw [hr', nats_concat, hm', max_val]
        simp only [max_lt_iff, hm, List.forall_mem_append, List.forall_mem_singleton]
    · simp only [bind_tc_ok]
      refine tail r m ?_ hm
      rw [cands_eq, h, hk, if_neg (by scalar_tac), List.append_nil]

/-! ## The named seed -/

theorem nats_injective {ty : UScalarTy} : Function.Injective (nats (ty := ty)) :=
  List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h

theorem count_loop_spec (s : Slice (Array U8 32#usize)) (i n : Usize) (hi : i.val < s.val.length)
    (hn : n.val = s.val.length) :
    named_loop0_loop0 ⟨0#usize, n⟩ s i 0#usize ⦃ c =>
      c.val = (s.val.map fun y => nats y.val).count (nats s.val[i.val].val) ⦄ := by
  unfold named_loop0_loop0
  refine index_loop _ (fun j c => c.val = ((s.val.map fun y => nats y.val).take j).count (nats s.val[i.val].val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' c hl e h
    unfold named_loop0_loop0.body
    simp only [e, bind_tc_ok]
    have hc : c.val ≤ l.val := h ▸ List.count_le_length.trans (List.length_take_le ..)
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    rw [array_eq]
    simp only [bind_tc_ok]
    have next : ((s.val.map fun y => nats y.val).take (l.val + 1)).count (nats s.val[i.val].val) =
        c.val + if a = a1 then 1 else 0 := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.count_append, ← h, List.count_singleton,
        List.getElem_map, ← ha, ← ha1]
      have : nats a.val = nats a1.val ↔ a = a1 :=
        ⟨fun q => Aeneas.Std.Array.ext _ _ (nats_injective q), fun q => by rw [q]⟩
      simp only [beq_iff_eq, this]
    split
    · rename_i q
      step as ⟨c1, h1⟩
      exact ⟨_, rfl, by rw [next, if_pos (of_decide_eq_true q), h1]⟩
    · rename_i q
      simp only [spec_ok]
      exact ⟨_, rfl, by rw [next, if_neg fun w => q (decide_eq_true w)]; rfl⟩
  · rintro it it' c e h
    unfold named_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp [hn])]⟩

@[step] theorem named_value (st : setup.Setup) (s : Slice (Array U8 32#usize)) :
    named st s ⦃ r => r.map (fun y => nats y.val) = (s.val.map fun y => nats y.val).find?
      fun y => st.t.val ≤ (s.val.map fun y => nats y.val).count y ∧ y ≠ List.replicate 32 0 ⦄ := by
  unfold named named_loop0
  generalize hL : (s.val.map fun y => nats y.val) = L
  have hlen : L.length = s.val.length := by rw [← hL, List.length_map]
  refine span_scan stepsSize _ (fun j => ∀ y ∈ L.take j, ¬ (st.t.val ≤ L.count y ∧ y ≠ List.replicate 32 0)) _ _ _
    (by simp) ?_ ?_
  · rintro i it it' - hi e h
    unfold named_loop0.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < s.val.length := by scalar_tac
    apply spec_bind (count_loop_spec s i _ hi' (by simp))
    intro c hc
    have el : L[i.val] = nats s.val[i.val].val := by simp only [← hL, List.getElem_map]
    rw [hL, ← el] at hc
    have zero : s.val[i.val] = Array.repeat 32#usize 0#u8 ↔ L[i.val] = List.replicate 32 0 := by
      rw [el, show List.replicate 32 0 = nats (Array.repeat 32#usize 0#u8).val from by simp [nats]]
      exact ⟨fun q => by rw [q], fun q => Aeneas.Std.Array.ext _ _ (nats_injective q)⟩
    split
    · have big : st.t.val ≤ L.count L[i.val] := by scalar_tac
      step as ⟨a1, ha1⟩
      rw [array_ne, ha1]
      simp only [bind_tc_ok]
      split
      · rename_i q
        step as ⟨a, ha⟩
        refine .inr ⟨_, rfl, ?_⟩
        rw [Option.map_some, ha, ← el]
        symm
        refine List.find?_eq_some_iff_getElem.2
          ⟨decide_eq_true ⟨big, mt zero.2 (of_decide_eq_true q)⟩, i.val, by omega, rfl, fun j hj => ?_⟩
        have := h L[j] (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)
        rw [decide_eq_false this]; rfl
      · rename_i q
        simp only [spec_ok]
        refine .inl ⟨trivial, ?_⟩
        rw [List.take_succ_eq_append_getElem (by omega), List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨h, fun c => q (decide_eq_true (mt zero.1 c.2))⟩
    · simp only [spec_ok]
      refine .inl ⟨trivial, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨h, fun c => absurd c.1 (by scalar_tac)⟩
  · rintro it it' e h
    unfold named_loop0.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, (List.find?_eq_none.2 fun y hy => ?_).symm⟩
    rw [List.take_of_length_le (by simp [hlen])] at h
    exact fun c => h y hy (of_decide_eq_true c)

/-! ## The claims -/

theorem packing : Packing := ⟨packed_len_spec, fun n _ => first_spec n, pack_spec, unpack_spec⟩

theorem named_spec : Named := named_value

end Refine.Seed.Proof
