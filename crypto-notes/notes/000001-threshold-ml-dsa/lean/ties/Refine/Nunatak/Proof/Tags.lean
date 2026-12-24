import Refine.Nunatak.Statement.Parts
import Refine.Nunatak.Proof.Gf
import Refine.Nunatak.Proof.Fill
import Refine.Nunatak.Proof.Bits
import Refine.Nunatak.Proof.Wipe
import Refine.Mldsa.Proof.Scalar
/-! # The tags of the crate are the model's -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open nunatak Gf

theorem tag_rows : params.TAG_ROWS = 9#usize := by unfold params.TAG_ROWS; rfl
theorem tag_iff {a : RustTag} {x : Tag} :
    IsTag a x ↔ ∀ j : Fin 9, (a.val[j.val]!).val < q ∧ (((a.val[j.val]!).val : ℕ) : Fq) = x j := by
  rw [IsTag, below_iff]
  refine ⟨fun h j => ?_, fun h => ⟨a.property, fun j => val_of_cast (h j).1 (h j).2⟩⟩
  rw [h.2 j]; exact ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩

@[step] theorem plus_spec (a b : RustTag) {x y : Tag} (ha : IsTag a x) (hb : IsTag b y) :
    nunatak.tags.plus a b ⦃ t => IsTag t (x + y) ⦄ := by
  unfold tags.plus tags.plus_loop
  rw [tag_iff] at ha hb
  rw [tag_rows]
  refine WP.spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (a.val[j]!).val + (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr => tag_iff.2 fun j => ?_
  · intro i it it' z _ hi e _ _
    have hi : i.val < 9 := hi
    simp only [tags.plus_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [bang] at hu hv
    have := hu ▸ (ha ⟨_, hi⟩).1
    have := hv ▸ (hb ⟨_, hi⟩).1
    step as ⟨w, hw, hw'⟩
    step as ⟨z', hz⟩
    exact ⟨w, hw, by rw [hw', hu, hv], by rw [hz]⟩
  · intro it it' z e
    simp [tags.plus_loop.body, e]
  · have := hr.1 j (by simp) j.2
    exact ⟨this.1, by rw [this.2, (ha j).2, (hb j).2]; rfl⟩
@[step] theorem minus_spec (a b : RustTag) {x y : Tag} (ha : IsTag a x) (hb : IsTag b y) :
    nunatak.tags.minus a b ⦃ t => IsTag t (x - y) ⦄ := by
  unfold tags.minus tags.minus_loop
  rw [tag_iff] at ha hb
  rw [tag_rows]
  refine WP.spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (a.val[j]!).val - (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr => tag_iff.2 fun j => ?_
  · intro i it it' z _ hi e _ _
    have hi : i.val < 9 := hi
    simp only [tags.minus_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [bang] at hu hv
    have := hu ▸ (ha ⟨_, hi⟩).1
    have := hv ▸ (hb ⟨_, hi⟩).1
    step as ⟨w, hw, hw'⟩
    step as ⟨z', hz⟩
    exact ⟨w, hw, by rw [hw', hu, hv], by rw [hz]⟩
  · intro it it' z e
    simp [tags.minus_loop.body, e]
  · have := hr.1 j (by simp) j.2
    exact ⟨this.1, by rw [this.2, (ha j).2, (hb j).2]; rfl⟩
@[step] theorem same_spec (a b : RustTag) : nunatak.tags.same a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold tags.same
  have loop : tags.same_loop ⟨0#usize, params.TAG_ROWS⟩ a b 0#u32 ⦃ d => d.val = 0 ↔ ∀ j < 9, a.val[j]! = b.val[j]! ⦄ := by
    unfold tags.same_loop
    rw [tag_rows]
    refine index_loop _ (fun k d => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' d hi e h
      have hi : i.val < 9 := hi
      simp only [tags.same_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [bang] at hu hv
      rw [hz, UScalar.val_or, Nat.or_eq_zero_iff, h, hw, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← hu, ← hv]
      exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩
    · intro it it' d e h
      simp only [tags.same_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨d, hd⟩
  step as ⟨i, hi⟩
  have e : d = 0#u32 ↔ d.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [hi, decide_eq_true_iff, e, hd]
  refine ⟨fun h => Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => ?_), fun h _ _ => h ▸ rfl⟩
  rw [bang, bang, h j (by simpa using h1)]
theorem IsTag.inj {a b : RustTag} {x y : Tag} (ha : IsTag a x) (hb : IsTag b y) : a = b ↔ x = y := by
  constructor
  · rintro rfl
    exact funext fun j => ((tag_iff.1 ha j).2.symm.trans (tag_iff.1 hb j).2)
  · rintro rfl
    refine Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ h => UScalar.eq_of_val_eq h) ?_)
    exact Eq.trans ha (Eq.symm hb)

theorem le_three (t : ℕ) : le 3 t = [Fin.ofNat 256 t, Fin.ofNat 256 (t / 256), Fin.ofNat 256 (t / 65536)] := by
  simp [le, List.range_succ]
@[step] theorem encode_spec (a : RustTag) (out : alloc.vec.Vec U8) {x : Tag} (ha : IsTag a x)
    (h : out.val.length + 27 ≤ Usize.max) :
    nunatak.tags.encode a out ⦃ r => bytes r.val = bytes out.val ++ tagBytes x ⦄ := by
  unfold tags.encode tags.encode_loop
  rw [tag_rows, tagBytes, bitPack_eq]
  set N := Nat.ofDigits (2 ^ 24) (List.ofFn fun r => (x r).val)
  refine index_loop _ (fun k o => bytes o.val = bytes out.val ++ le (3 * k) N) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · intro r it it' o hi e hI
    have hi : r.val < 9 := hi
    have hl : o.val.length = out.val.length + 3 * r.val := by simpa using congrArg List.length hI
    simp only [tags.encode_loop.body, e, bind_tc_ok]
    step*
    · rw [out1_post, List.length_append, List.length_singleton]; omega
    · rw [out2_post, out1_post, List.length_append, List.length_append, List.length_singleton, List.length_singleton]; omega
    refine ⟨_, rfl, ?_⟩
    have d : N / 256 ^ (3 * r.val) % 256 ^ 3 = (a.val[r.val]!).val := by
      have := ofDigits_digit 24 (List.ofFn fun r => (x r).val) (fun y hy => by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
        exact lt_trans (ZMod.val_lt (x k)) (by norm_num [q])) r.val (by simpa using hi)
      rw [List.getElem_ofFn, ← (below_iff.1 ha).2 ⟨_, hi⟩] at this
      rw [← this, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, show 8 * (3 * r.val) = 24 * r.val by ring]
    rw [Nat.mul_succ, le_add, ← le_mod 3, d, le_three, out3_post, out2_post, out1_post]
    simp only [bytes_append, hI, List.append_assoc, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
    have b (u : U32) (v : U8) (n : ℕ) (h : v = UScalar.cast .U8 u) (h' : u.val = n) : byte v = Fin.ofNat 256 n :=
      Fin.ext (by rw [byte_val, h, UScalar.cast_val_eq, h']; rfl)
    rw [b _ _ _ i1_post (by rw [i_post, bang]), b _ _ _ i4_post (by rw [i3_post, i2_post, bang, Nat.shiftRight_eq_div_pow]),
      b _ _ _ i7_post (by rw [i6_post, i5_post, bang, Nat.shiftRight_eq_div_pow])]
  · intro it it' o e hI
    simp only [tags.encode_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem bitsAt_three (x : List U8) (a j : ℕ) (h : a + 3 * j + 3 ≤ x.length) : bitsAt 24 (bytes x) a j =
    (x[a + 3 * j]!).val + 256 * (x[a + 3 * j + 1]!).val + 65536 * (x[a + 3 * j + 2]!).val := by
  have d (m : ℕ) (hm : m < 3) : number ((bytes x).drop a) / 256 ^ (3 * j) / 256 ^ m % 256 = (x[a + 3 * j + m]!).val := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, number_digit _ _ (by simp; omega), ← bang _ _ (by omega)]
    simp [bytes, Nat.add_assoc]
  have d0 := d 0 (by norm_num); have d1 := d 1 (by norm_num); have d2 := d 2 (by norm_num)
  rw [bitsAt, show 2 ^ (24 * j) = 256 ^ (3 * j) by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; ring]
  rw [Nat.add_zero] at d0
  omega
@[step] theorem decode_spec (xs : Slice U8) (a : Usize) (h : a.val + 27 ≤ xs.val.length) :
    nunatak.tags.decode xs a ⦃ r => match r, residuesAt 24 9 (bytes xs.val) a.val with
      | some t, some x => IsTag t x
      | none, none => True
      | _, _ => False ⦄ := by
  unfold tags.decode
  have loop (s : RustTag) : tags.decode_loop ⟨0#usize, params.TAG_ROWS⟩ xs a s true ⦃ r =>
      (∀ j < 9, (r.1.val[j]!).val = bitsAt 24 (bytes xs.val) a.val j) ∧
      (r.2 = true ↔ ∀ j < 9, bitsAt 24 (bytes xs.val) a.val j < q) ⦄ := by
    unfold tags.decode_loop
    rw [tag_rows]
    refine index_loop _ (fun k r => (∀ j < k, (r.1.val[j]!).val = bitsAt 24 (bytes xs.val) a.val j) ∧
      (r.2 = true ↔ ∀ j < k, bitsAt 24 (bytes xs.val) a.val j < q)) _ _ _ (s, true) (by simp) (by simp) ?_ ?_
    · rintro r it it' ⟨t, below⟩ hi e ⟨h1, h2⟩
      have hi : r.val < 9 := hi
      have hQ := Mldsa.Q_val
      dsimp only at h1 h2
      simp only [tags.decode_loop.body, e, bind_tc_ok]
      step*
      have l1 := i1.hBounds; have l4 := i4.hBounds; have l9 := i9.hBounds
      have e2 : i2.val = i1.val := by rw [i2_post, U8.cast_U32_val_eq]
      have e6 : i6.val = i4.val * 2 ^ 8 := by
        rw [i6_post, i5_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      have e11 : i11.val = i9.val * 2 ^ 16 := by
        rw [i11_post, i10_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      have e7 : i7.val = i2.val + i6.val := by rw [i7_post, Scalar.or_high (k := 8) (by scalar_tac) e6, e6]
      have e12 : i12.val = bitsAt 24 (bytes xs.val) a.val r.val := by
        rw [i12_post, Scalar.or_high (k := 16) (by scalar_tac) e11, e7, e2, e6, bitsAt_three _ _ _ (by omega), i1_post,
          i4_post, i9_post, bang, bang, bang, i3_post, i8_post, at_post, i_post]
        ring
      have e14 : i14 = i12 := by rw [i14_post, bang, t1_post, set_bang _ _ _ _ hi, if_pos rfl]
      have lt := bitsAt_lt 24 (bytes xs.val) a.val r.val
      have eb : b = true ↔ bitsAt 24 (bytes xs.val) a.val r.val < q := by
        have e : i16 = 0#u32 ↔ i16.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        rw [b_post, decide_eq_true_iff, e, i16_post, i15_post, core.num.U32.wrapping_sub_val_eq, e14, e12, i13_post, hQ,
          Mldsa.size32, Nat.shiftRight_eq_div_pow, Mldsa.q_val]
        omega
      refine ⟨_, rfl, fun j hj => ?_, ?_⟩
      · dsimp only
        rw [t1_post, set_bang _ _ _ _ hi]
        split
        · rename_i hj'; rw [hj']; exact e12
        · exact h1 j (by omega)
      · dsimp only
        rw [Bool.and_eq_true, h2, eb, Nat.forall_lt_succ_right]
    · rintro it it' ⟨t, below⟩ e h
      simp only [tags.decode_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  refine WP.spec_bind (loop _) ?_
  rintro ⟨t, below⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  show WP.spec (if below = true then ok (some t) else ok none) _
  unfold residuesAt
  by_cases hb : below = true
  · rw [if_pos hb, if_pos (h2.1 hb)]
    exact (WP.spec_ok _).2 (tag_iff.2 fun j => by rw [h1 j j.2]; exact ⟨h2.1 hb j j.2, rfl⟩)
  · rw [if_neg hb, if_neg fun h => hb (h2.2 h)]
    exact (WP.spec_ok _).2 trivial

theorem tag_count : tags.KEY_TAGS = 256#usize := by unfold tags.KEY_TAGS; rfl
theorem zero_tag : IsTag (Array.repeat 9#usize 0#u32) 0 := tag_iff.2 fun j => by
  have : (Array.repeat 9#usize 0#u32).val[j.val]! = 0#u32 := by fin_cases j <;> rfl
  rw [this]; exact ⟨by decide, rfl⟩
@[step] theorem combine_spec (p : Mldsa.Poly) (u : Slice RustTag) {c : Fin 256 → ℤ} {U : Fin 256 → Tag}
    (hp : IsChallenge p c) (hu : IsTags u.val U) : nunatak.tags.combine p u ⦃ t => IsTag t (combine c U) ⦄ := by
  unfold tags.combine tags.combine_loop
  rw [tag_count]
  refine index_loop _ (fun k t => IsTag t (∑ j ∈ Finset.range k, if h : j < 256 then c ⟨j, h⟩ • U ⟨j, h⟩ else 0)) _ _ _ _
    (by simp) zero_tag ?_ ?_
  · intro k it it' t hk e hI
    have hk : k.val < 256 := hk
    have hl := hu.1
    have hQ := Mldsa.Q_val
    have hc := (below_iff.1 hp.1).2 ⟨_, hk⟩
    have h1 := hp.2.1 ⟨_, hk⟩
    have hU := hu.2 ⟨_, hk⟩
    rw [Finset.sum_range_succ, dif_pos hk]
    dsimp only at hc hU
    generalize c ⟨k.val, hk⟩ = z at hc h1 ⊢
    simp only [tags.combine_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [bang] at hi
    have hz : z = 0 ∨ z = 1 ∨ z = -1 := by omega
    split
    · rename_i h
      have h : i.val = 1 := by rw [h]; rfl
      step as ⟨a, ha⟩
      rw [bang] at ha
      step with plus_spec t a hI (ha ▸ hU) as ⟨s, hs⟩
      refine ⟨_, rfl, ?_⟩
      obtain rfl : z = 1 := by
        rw [← hi, h] at hc
        rcases hz with rfl | rfl | rfl
        · exact absurd hc (by decide +kernel)
        · rfl
        · exact absurd hc (by decide +kernel)
      rwa [one_smul]
    · rename_i h
      have h : i.val ≠ 1 := fun h' => h (UScalar.eq_of_val_eq h')
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [bang, ← hi] at hi1
      subst hi1
      split
      · rename_i h2
        have h2 : i1.val = 8380416 := by rw [h2]; omega
        step as ⟨a, ha⟩
        rw [bang] at ha
        step with minus_spec t a hI (ha ▸ hU) as ⟨s, hs⟩
        refine ⟨_, rfl, ?_⟩
        obtain rfl : z = -1 := by
          rw [← hi, h2] at hc
          rcases hz with rfl | rfl | rfl
          · exact absurd hc (by decide +kernel)
          · exact absurd hc (by decide +kernel)
          · rfl
        rwa [neg_one_smul, ← sub_eq_add_neg]
      · rename_i h2
        have h2 : i1.val ≠ 8380416 := fun h' => h2 (UScalar.eq_of_val_eq (by omega))
        refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
        obtain rfl : z = 0 := by
          rw [← hi] at hc
          rcases hz with rfl | rfl | rfl
          · rfl
          · exact absurd (hc.trans (by decide +kernel)) h
          · exact absurd (hc.trans (by decide +kernel)) h2
        rwa [zero_smul, add_zero]
  · intro it it' t e hI
    simp only [tags.combine_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show (256#usize).val = 256 from rfl, Finset.sum_range] at hI
    simpa only [Fin.is_lt, dif_pos, Fin.eta, combine] using hI

theorem dot_spec (a : Slice U32) (f : Usize) (x : Slice U32) (n : Usize) (hf : f.val + n.val ≤ a.val.length)
    (hn : n.val ≤ x.val.length) (ha : ∀ j < n.val, (a.val[f.val + j]!).val < q) (hx : ∀ j < n.val, (x.val[j]!).val < q) :
    tags.dot a f x n ⦃ r => r.val < q ∧
      (r.val : Fq) = ∑ j ∈ Finset.range n.val, ((a.val[f.val + j]!).val : Fq) * (x.val[j]!).val ⦄ := by
  unfold tags.dot
  have loop : tags.dot_loop ⟨0#usize, n⟩ a f x 0#u64 ⦃ s => s.val < 2 ^ 52 ∧
      (s.val : Fq) = ∑ j ∈ Finset.range n.val, ((a.val[f.val + j]!).val : Fq) * (x.val[j]!).val ⦄ := by
    unfold tags.dot_loop
    refine index_loop _ (fun k s => s.val ≤ 2 ^ 23 + k % 16 * 2 ^ 46 ∧
      (s.val : Fq) = ∑ j ∈ Finset.range k, ((a.val[f.val + j]!).val : Fq) * (x.val[j]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' s hk e ⟨h1, h2⟩
      simp only [tags.dot_loop.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨s1, es⟩
      step as ⟨i7, e7⟩
      rw [bang, e1] at e2
      rw [bang] at e4
      have b2 : i2.val < 2 ^ 23 := lt_trans (e2 ▸ ha _ hk) (by norm_num [q])
      have b4 : i4.val < 2 ^ 23 := lt_trans (e4 ▸ hx _ hk) (by norm_num [q])
      have b6 : i2.val * i4.val < 2 ^ 46 := lt_of_lt_of_eq (Nat.mul_lt_mul'' b2 b4) (by norm_num)
      have v6 : i6.val = i2.val * i4.val := by
        rw [e6, core.num.U64.wrapping_mul_val_eq, e3, e5, U32.cast_U64_val_eq, U32.cast_U64_val_eq, Mldsa.size64]
        exact Nat.mod_eq_of_lt (by omega)
      have vs : s1.val = s.val + i2.val * i4.val := by
        rw [es, core.num.U64.wrapping_add_val_eq, v6, Mldsa.size64]; exact Nat.mod_eq_of_lt (by omega)
      have cs : (s1.val : Fq) = ∑ j ∈ Finset.range (k.val + 1), ((a.val[f.val + j]!).val : Fq) * (x.val[j]!).val := by
        rw [Finset.sum_range_succ, ← h2, vs, ← e2, ← e4]; push_cast; rfl
      split
      · step as ⟨i8, e8⟩
        step as ⟨s2, e9⟩
        have : s2.val = s1.val % q := by rw [e9, U32.cast_U64_val_eq, e8]
        refine ⟨_, rfl, ?_, by rw [this, ZMod.natCast_mod, cs]⟩
        have := Nat.mod_lt s1.val (show 0 < q by decide)
        rw [Mldsa.q_val] at *
        omega
      · rename_i h
        have : i7.val ≠ 15 := fun h' => h (UScalar.eq_of_val_eq h')
        exact (WP.spec_ok _).2 ⟨_, rfl, by omega, cs⟩
    · rintro it it' s e ⟨h1, h2⟩
      simp only [tags.dot_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, by omega, h2⟩
  step with loop as ⟨s, h1, h2⟩
  step as ⟨r, hr⟩
  exact ⟨hr ▸ Nat.mod_lt _ (by decide), by rw [hr, ZMod.natCast_mod, h2]⟩

theorem flat_get {α : Type} {n L : ℕ} (f : Fin n → List α) (h : ∀ r, (f r).length = L) (r : Fin n) (i : ℕ) (hi : i < L) :
    (List.ofFn f).flatten[r.val * L + i]? = (f r)[i]? := by
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun r => ?_) r
    · rw [List.getElem?_append_left (by simpa [h] using hi)]; simp
    · rw [List.getElem?_append_right (by rw [h, Fin.val_succ]; nlinarith), h, Fin.val_succ,
        show (r.val + 1) * L + i - L = r.val * L + i by rw [Nat.succ_mul]; omega, ih _ fun r => h _]
theorem rows_get {n a b : ℕ} (f : Fin n → Fin a → ℕ) (g : Fin n → Fin b → ℕ) (l : List U32)
    (h : nats l = (List.ofFn fun r => List.ofFn (f r) ++ List.ofFn (g r)).flatten) : l.length = n * (a + b) ∧
    (∀ r i, (l[r.val * (a + b) + i.val]!).val = f r i) ∧ ∀ r i, (l[r.val * (a + b) + a + i.val]!).val = g r i := by
  have hl : l.length = n * (a + b) := by
    have := congrArg List.length h
    simpa [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn] using this
  have lt (r : Fin n) (i : ℕ) (hi : i < a + b) : r.val * (a + b) + i < l.length := by
    have := r.2; rw [hl]; nlinarith
  refine ⟨hl, fun r i => ?_, fun r i => ?_⟩
  · have := congrArg (·[r.val * (a + b) + i.val]?) h
    rw [flat_get _ (L := a + b) (by simp) r _ (by omega), List.getElem?_append_left (by simp)] at this
    rw [← bang _ _ (lt r _ (by omega))]
    simpa [nats, lt r i (by omega)] using this
  · have := congrArg (·[r.val * (a + b) + (a + i.val)]?) h
    rw [flat_get _ (L := a + b) (by simp) r _ (by omega), List.getElem?_append_right (by simp)] at this
    rw [Nat.add_assoc, ← bang _ _ (lt r _ (by omega))]
    simpa [nats, lt r (a + i) (by omega)] using this
theorem IsChi.length {c χ} (h : IsChi c χ) : c.values.val.length = 25344 := (rows_get _ _ _ h).1
theorem IsChi.left {c χ} (h : IsChi c χ) (r : Fin 9) (i : Fin (5 * 256)) :
    (c.values.val[r.val * 2816 + i.val]!).val = ((χ r).1 i).val := (rows_get _ _ _ h).2.1 r i
theorem IsChi.right {c χ} (h : IsChi c χ) (r : Fin 9) (i : Fin (6 * 256)) :
    (c.values.val[r.val * 2816 + 1280 + i.val]!).val = ((χ r).2 i).val := (rows_get _ _ _ h).2.2 r i
theorem tag_columns : tags.TAG_COLUMNS ⦃ n => n.val = 2816 ⦄ := by
  unfold tags.TAG_COLUMNS params.NONCE_LEN params.COMMIT_LEN
  step*

@[step] theorem apply_spec (c : nunatak.tags.Chi) (x x2 : Slice U32) {χ : Chi} {v : ModPair} (hc : IsChi c χ)
    (hx : IsPair x.val x2.val v) : nunatak.tags.Chi.apply c x x2 ⦃ t => IsTag t (applyChi χ v) ⦄ := by
  unfold tags.Chi.apply tags.Chi.apply_loop
  rw [tag_rows]
  have l := hc.length
  have dv : (alloc.vec.Vec.deref c.values).val = c.values.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨l1, g1⟩ := below_iff.1 hx.1
  obtain ⟨l2, g2⟩ := below_iff.1 hx.2
  have n1 : params.NONCE_LEN.val = 5 * 256 := by unfold params.NONCE_LEN; rfl
  have n2 : params.COMMIT_LEN.val = 6 * 256 := by unfold params.COMMIT_LEN; rfl
  refine WP.spec_mono (fill_loop _ (fun j t => t.val < q ∧ ∀ h : j < 9, (t.val : Fq) = applyChi χ v ⟨j, h⟩) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr => tag_iff.2 fun j => ⟨(hr.1 j (by simp) j.2).1, (hr.1 j (by simp) j.2).2 j.2⟩
  · intro r it it' z _ hr e _ _
    have hr : r.val < 9 := hr
    simp only [tags.Chi.apply_loop.body, e, bind_tc_ok]
    step with tag_columns as ⟨n, en⟩
    step as ⟨row, er⟩
    rw [en] at er
    step with dot_spec (alloc.vec.Vec.deref c.values) row x params.NONCE_LEN (by rw [dv]; omega) (by omega)
      (fun j hj => by
        have := hc.left ⟨_, hr⟩ ⟨j, by omega⟩
        exact lt_of_eq_of_lt (by rw [er, dv]; exact this) (ZMod.val_lt _))
      (fun j hj => lt_of_eq_of_lt (g1 ⟨j, by omega⟩) (ZMod.val_lt _)) as ⟨d1, b1, e1⟩
    step as ⟨i2, e2⟩
    step with dot_spec (alloc.vec.Vec.deref c.values) i2 x2 params.COMMIT_LEN (by rw [dv]; omega) (by omega)
      (fun j hj => by
        have := hc.right ⟨_, hr⟩ ⟨j, by omega⟩
        exact lt_of_eq_of_lt (by rw [e2, er, n1, dv]; exact this) (ZMod.val_lt _))
      (fun j hj => lt_of_eq_of_lt (g2 ⟨j, by omega⟩) (ZMod.val_lt _)) as ⟨d2, b2, e3⟩
    step as ⟨s, bs, es⟩
    step as ⟨t, et⟩
    refine ⟨s, bs, fun h => ?_, by rw [et]⟩
    rw [es, e1, e3, e2, er, n1, n2, dv, Finset.sum_range, Finset.sum_range, applyChi]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [g1, ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val ((χ _).1 i), ← hc.left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [g2, ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val ((χ _).2 i), ← hc.right]
  · intro it it' z e
    simp [tags.Chi.apply_loop.body, e]

theorem tag_field_len : tags.FIELD_BYTES = 32#usize := by unfold tags.FIELD_BYTES; rfl
@[step] theorem field_bytes_spec (x : nunatak.field.Gf256) :
    nunatak.tags.field_bytes x ⦃ b => bytes b.val = fieldBytes (gf x) ⦄ := by
  unfold tags.field_bytes
  step as ⟨s, back, es, eb⟩
  step with gf_to_bytes_spec x s (by rw [es]; simp) as ⟨s1, e1⟩
  rw [eb, Array.from_slice_val _ _ (by simpa using congrArg List.length e1), e1, fieldBytes, gfCode_gf]
@[step] theorem field_from_spec (b : Slice U8) (a : Usize) (h : a.val + 32 ≤ b.val.length) :
    nunatak.tags.field_from b a ⦃ x => gf x = fieldAt (bytes b.val) a.val ⦄ := by
  unfold tags.field_from
  rw [tag_field_len]
  step as ⟨i, ei⟩
  step as ⟨s, es, ls⟩
  step with gf_from_bytes_spec s (by scalar_tac) as ⟨o, y, eo, ey⟩
  subst eo
  refine (WP.spec_ok _).2 ?_
  rw [gf, ← num, ey, es, List.slice, ei, Nat.add_sub_cancel_left, bytes_take, bytes_drop, fieldAt]
@[step] theorem field_mac_spec (d b x : nunatak.field.Gf256) :
    nunatak.tags.field_mac d b x ⦃ y => gf y = gf d * gf x + gf b ⦄ := by
  unfold tags.field_mac
  step as ⟨g, eg⟩
  step as ⟨y, ey⟩
  rw [ey, eg]

theorem number_sum (l : List U8) : number (bytes l) = ∑ i ∈ Finset.range l.length, (l[i]!).val * 256 ^ i := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    rw [bytes_cons, number_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, pow_succ, pow_zero, byte_val, Nat.mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
theorem sum_pairs (f : ℕ → ℕ) (n : ℕ) : ∑ j ∈ Finset.range (2 * n), f j * 16 ^ j =
    ∑ i ∈ Finset.range n, (f (2 * i) + 16 * f (2 * i + 1)) * 256 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
    norm_num only; ring
theorem eta_block_spec (e : Slice U8) (block : Std.Array U8 32#usize) (first : Usize) (hl : first.val + 64 ≤ e.val.length)
    (he : ∀ j < e.val.length, (e.val[j]!).val < 16) :
    tags.eta_tag_loop0_loop0 ⟨0#usize, tags.FIELD_BYTES⟩ e block first ⦃ r =>
      number (bytes r.val) = ∑ j ∈ Finset.range 64, (e.val[first.val + j]!).val * 16 ^ j ⦄ := by
  unfold tags.eta_tag_loop0_loop0
  rw [tag_field_len]
  refine WP.spec_mono (fill_loop _ (fun j v => v.val = (e.val[first.val + 2 * j]!).val + 16 * (e.val[first.val + (2 * j + 1)]!).val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' z _ hk e' _ _
    have hk : k.val < 32 := hk
    simp only [tags.eta_tag_loop0_loop0.body, e', bind_tc_ok]
    step*
    rw [bang, i2_post, i1_post] at i3_post
    rw [bang, i7_post, i6_post, i5_post, Nat.add_assoc] at i8_post
    have b3 : i3.val < 16 := i3_post ▸ he _ (by omega)
    have b8 : i8.val < 16 := i8_post ▸ he _ (by omega)
    have e4 : i4.val = i3.val := by rw [i4_post, Scalar.and_low (k := 4) rfl]; omega
    have e9 : i9.val = i8.val := by rw [i9_post, Scalar.and_low (k := 4) rfl]; omega
    have e10 : i10.val = i8.val * 2 ^ 4 := by
      rw [i10_post, e9, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    refine ⟨i11, ?_, by rw [a_post]⟩
    rw [i11_post, Scalar.or_high (k := 4) (by omega) e10, e4, ← i3_post, ← i8_post]; ring
  · intro it it' z e'
    simp [tags.eta_tag_loop0_loop0.body, e']
  · rw [number_sum, r.property, show 64 = 2 * 32 from rfl, sum_pairs fun j => (e.val[first.val + j]!).val]
    exact Finset.sum_congr rfl fun i hi => by rw [hr.1 i (by simp) (Finset.mem_range.1 hi)]
@[step] theorem eta_tag_spec (d b : nunatak.field.Gf256) (e : Slice U8) {η : Eta} (he : Below 16 e.val η) :
    nunatak.tags.eta_tag d b e ⦃ y => gf y = etaMac.tag (gf d, gf b) η ⦄ := by
  unfold tags.eta_tag
  obtain ⟨hl, hg⟩ := below_iff.1 he
  have lt : ∀ j < e.val.length, (e.val[j]!).val < 16 := fun j hj =>
    lt_of_eq_of_lt (hg ⟨j, by omega⟩) (ZMod.val_lt _)
  let X (m : ℕ) : GF := gfOf (∑ j ∈ Finset.range 64, (e.val[64 * m + j]!).val * 16 ^ j)
  have loop (z : field.Gf256) (hz : gf z = 0) (s : Std.Array U8 32#usize) :
      tags.eta_tag_loop0 ⟨0#usize, tags.ETA_BLOCKS⟩ d e z s ⦃ r =>
        gf r.1 = ∑ j ∈ Finset.range 24, X (24 - 1 - j) * gf d ^ (24 - j) ⦄ := by
    have h24 : tags.ETA_BLOCKS = 24#usize := by unfold tags.ETA_BLOCKS; rfl
    unfold tags.eta_tag_loop0
    rw [h24]
    refine index_loop _ (fun k r => gf r.1 = ∑ j ∈ Finset.range k, X (24 - 1 - j) * gf d ^ (k - j)) _ _ _ (z, s)
      (by simp) (by simpa using hz) ?_ ?_
    · rintro k it it' ⟨y, block⟩ hk e' hI
      have hk : k.val < 24 := hk
      dsimp only at hI
      simp only [tags.eta_tag_loop0.body, e', bind_tc_ok, h24]
      have h32 : tags.FIELD_BYTES.val = 32 := by rw [tag_field_len]; rfl
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨first, ef⟩
      have ef' : first.val = 64 * (24 - 1 - k.val) := by rw [ef, ei, e2, e1, h32]
      step with eta_block_spec e block first (by omega) lt as ⟨bl, eb⟩
      step as ⟨s', es⟩
      have ls : s'.val.length = 32 := by rw [es]; simp
      step as ⟨g, eg⟩
      step as ⟨g1, eg1⟩
      step as ⟨y1, ey⟩
      refine ⟨_, rfl, ?_⟩
      have : gf g = X (24 - 1 - k.val) := by
        rw [eg, fieldAt, List.drop_zero, List.take_of_length_le (by simpa using ls.le), es,
          Array.val_to_slice, eb, ef']
      dsimp only
      rw [ey, eg1, this, hI, Finset.sum_range_succ, add_mul, Finset.sum_mul, Nat.add_sub_cancel_left, pow_one]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
      rw [show k.val + 1 - j = k.val - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ, mul_assoc]
    · rintro it it' ⟨y, block⟩ e' hI
      simp only [tags.eta_tag_loop0.body, e', bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩
  step as ⟨z, ez⟩
  refine WP.spec_bind (loop z ez _) ?_
  rintro ⟨y, block⟩ hy
  dsimp only at hy ⊢
  step
  step as ⟨r, er⟩
  have : ∑ j ∈ Finset.range 24, X (24 - 1 - j) * gf d ^ (24 - j) = ∑ j ∈ Finset.range 24, X j * gf d ^ (j + 1) := by
    rw [← Finset.sum_range_reflect fun j => X j * gf d ^ (j + 1)]
    exact Finset.sum_congr rfl fun j hj => by
      rw [show 24 - 1 - j + 1 = 24 - j by have := Finset.mem_range.1 hj; omega]
  rw [er, hy, this, add_comm, Finset.sum_range]
  refine congrArg (gf b + ·) (Finset.sum_congr rfl fun j _ => congrArg (· * _) (congrArg gfOf ?_))
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hg ⟨64 * j.val + i.val, by omega⟩)
@[step] theorem eta_matches_spec (d b : nunatak.field.Gf256) (e : Slice U8) (y : nunatak.field.Gf256) {η : Eta}
    (he : Below 16 e.val η) :
    nunatak.tags.eta_matches d b e y ⦃ r => r = true ↔ gf y = etaMac.tag (gf d, gf b) η ⦄ := by
  unfold tags.eta_matches
  step with eta_tag_spec d b e he as ⟨g, eg⟩
  step as ⟨g1, e1⟩
  step as ⟨z, ez⟩
  step as ⟨r, er⟩
  rw [er, ez, e1, ← eg, CharTwo.add_eq_zero, eq_comm]
/-- The bytes of a field element name it again. -/
theorem fieldAt_fieldBytes (y : GF) (l x : Bytes) : fieldAt (l ++ (fieldBytes y ++ x)) l.length = y :=
  fieldAt_bytes l x y _ rfl
theorem fieldBytes_length (y : GF) : (fieldBytes y).length = 32 := length_fieldBytes y
theorem tagBytes_length (τ : Tag) : (tagBytes τ).length = 27 := length_tagBytes τ

end Refine.Nunatak
