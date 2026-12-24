import Refine.Nilas.Proof.Vector.Cells
import Refine.Mldsa.Proof.Pack
/-! # Packing -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry

theorem bitlen_mask {b : ℕ} (hb : 1 ≤ b) : Fips204.bitlen (2 ^ b - 1) = b := by
  have h : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have := Nat.one_le_two_pow (n := b - 1)
  refine le_antisymm (Nat.size_le.2 (by omega)) ?_
  have := (Nat.lt_size (m := b - 1) (n := 2 ^ b - 1)).2 (by omega)
  unfold Fips204.bitlen; omega

theorem number_split (y : Bytes) {k : ℕ} (hk : k ≤ y.length) :
    number (y.take k) = number y % 256 ^ k ∧ number (y.drop k) = number y / 256 ^ k := by
  have e : number y = number (y.take k) + 256 ^ k * number (y.drop k) := by
    have := Fips204.Pack.number_append (y.take k) (y.drop k)
    rwa [List.take_append_drop, List.length_take, min_eq_left hk] at this
  have l := number_lt (y.take k)
  rw [List.length_take, min_eq_left hk] at l
  rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity), Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l]
  simp

/-- Value j of the 32 b bytes of polynomial r is value 256 r + j of the whole string. -/
theorem field_part (y : Bytes) (b r j : ℕ) (hj : j < 256) (hl : 32 * r * b + 32 * b ≤ y.length) :
    number (Fips204.part y (32 * r * b) (32 * b)) / 2 ^ (b * j) % 2 ^ b = field b y (256 * r + j) := by
  have p (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
  rw [Fips204.part, (number_split _ (by rw [List.length_drop]; omega)).1, (number_split _ (by omega)).2, p, p, field,
    show 8 * (32 * b) = b * j + b * (256 - j) by rw [← mul_add, Nat.add_sub_cancel' hj.le]; ring, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_mul_of_pos_right _ (by omega))),
    Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

/-- unpack, on the string from place a on. -/
theorem unpack_at (x : Slice U8) (a r : ℕ) (i : Usize) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23)
    (hi : i.val = a + 32 * r * b.val) (hl : i.val + 32 * b.val ≤ x.val.length) :
    mldsa.encode.unpack x i b ⦃ w => Within (2 ^ b.val) 1 [w] ∧
      ∀ j < 256, (w.val[j]!).val = field b.val ((bytes x.val).drop a) (256 * r + j) ⦄ := by
  refine spec_mono (Refine.Mldsa.unpack_spec x i b hb1 (by omega) hl) fun w h => ⟨within_one.2 h.1, fun j hj => ?_⟩
  have e := congrArg (fun v : Fips204.R => v[(⟨j, hj⟩ : Fin 256)]) h.2
  simp only [Fips204.simpleBitUnpack_get, bitlen_mask hb1] at e
  rw [← field_part _ _ r j hj (by rw [List.length_drop, bytes_length]; omega), Fips204.part, List.drop_drop, ← hi]
  simp only [Refine.Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Nat.cast_inj] at e
  exact e

/-- Packing one polynomial at a time is packing flat. -/
theorem flat_pack (b n : ℕ) (f : ℕ → ℕ) (h : ∀ i < 256 * n, f i < 2 ^ b) :
    (List.range n).flatMap (fun r => bitPack b fun j : Fin 256 => f (256 * r + j)) = bitPack b fun i : Fin (n * 256) => f i := by
  rw [← Fips204.flatMap_bitPack b (fun i : Fin (n * 256) => f i) fun i => h i (by have := i.isLt; omega),
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => congrArg _ (funext fun k => ?_)
  show f _ = f (finProdFinEquiv (i, k)).val
  rw [finProdFinEquiv_apply_val, add_comm]

theorem ri_get (a : Words) (j : Fin 256) : ((Refine.Mldsa.ri a)[j]).toNat = (a.val[j.val]!).val := by
  simp only [Refine.Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]

/-- One turn of the packing loops: pack into the row, then append its first 32 b bytes. -/
theorem row_spec {α : Type} (a : Words) (b : U32) (row : Std.Array U8 736#usize) (out : alloc.vec.Vec U8)
    (k : alloc.vec.Vec U8 → Std.Array U8 736#usize → α) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23)
    (ha : Within (2 ^ b.val) 1 [a]) (ho : out.val.length + 32 * b.val ≤ Usize.max) :
    (do let (s, back) ← lift (Array.to_slice_mut row)
        let s1 ← mldsa.encode.pack a b s 0#usize
        let row1 := back s1
        let i1 ← vector.packed_len 1#usize b
        let s2 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row1 { «end» := i1 }
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
        ok (k out1 row1)) ⦃ r => ∃ o w, r = k o w ∧ o.val.length = out.val.length + 32 * b.val ∧
      bytes o.val = bytes out.val ++ bitPack b.val fun j : Fin 256 => (a.val[j.val]!).val ⦄ := by
  rw [within_one] at ha
  have hr : row.val.length = 736 := row.property
  step as ⟨s, back, es, eb⟩
  step with Refine.Mldsa.pack_spec a b s 0#usize hb1 (by omega) ha (by rw [es]; simp; omega) as ⟨s1, e1⟩
  have := usize_big
  step with packed_len_spec 1#usize b hb1 (by simp; omega) as ⟨i1, ei⟩
  obtain ⟨w1, w2⟩ := e1
  have hp := Fips204.simpleBitPack_length (Refine.Mldsa.ri a) (2 ^ b.val - 1)
  rw [bitlen_mask hb1] at hp
  have l1 : s1.val.length = 736 := by
    have := congrArg List.length w1
    simp only [bytes_length, List.length_append, List.length_take, List.length_drop, hp, es, hr] at this
    omega
  have v1 : (back s1).val = s1.val := by rw [eb]; exact Array.from_slice_val _ _ l1
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i1⟩ (back s1).to_slice
    (by show i1.val ≤ (back s1).to_slice.val.length; rw [to_slice_val, v1, l1]; omega) as ⟨s2, e2, l2⟩
  have l2' : s2.val.length = 32 * b.val := by rw [← Slice.length, l2]; omega
  step with extend_spec out s2 (by omega) as ⟨o, eo⟩
  refine ⟨o, _, rfl, by rw [eo, List.length_append, l2'], ?_⟩
  rw [eo, bytes_append, e2, to_slice_val, v1, List.slice, List.drop_zero, bytes_take, w1, List.take_zero,
    List.nil_append, List.take_left' (by rw [hp]; omega), Fips204.simpleBitPack_eq, bitlen_mask hb1]
  · exact congrArg _ (congrArg _ (funext fun j => by rw [ri_get]))
  · intro j; rw [bitlen_mask hb1, ri_get]; exact ha j j.isLt

@[step] theorem put_polys_spec (out : alloc.vec.Vec U8) (v : Slice Words) (n : Usize) (b : U32) (hn : n.val ≤ v.val.length)
    (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hv : Within (2 ^ b.val) n.val v.val)
    (ho : out.val.length + 32 * n.val * b.val ≤ Usize.max) :
    vector.put_polys out v n b ⦃ r => bytes r.val = bytes out.val ++ packed b.val n.val v.val ⦄ := by
  unfold vector.put_polys vector.put_polys_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Std.Array U8 736#usize) =>
    x.1.val.length = out.val.length + 32 * k * b.val ∧ bytes x.1.val = bytes out.val ++
      (List.range k).flatMap fun r => bitPack b.val fun j : Fin 256 => nat v.val (256 * r + j)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨o, row⟩ hi e ⟨h1, h2⟩
    simp only [vector.put_polys_loop.body, e, bind_tc_ok]
    step with read_slice v i (by omega) as ⟨a, ea⟩
    have : 32 * i.val * b.val + 32 * b.val ≤ 32 * n.val * b.val := by nlinarith
    refine spec_mono (row_spec a b row o (fun o w => cont (it', o, w)) hb1 hb (ea ▸ within_iff.1 hv _ hi)
      (by dsimp only at h1; omega)) ?_
    rintro _ ⟨o', w, rfl, l, e'⟩
    refine ⟨(o', w), rfl, by dsimp only at h1 ⊢; rw [l, h1]; ring, ?_⟩
    rw [e', h2, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton, ea]
    congr 3; funext j
    have := j.isLt
    rw [nat, show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega]
  · rintro it it' ⟨o, row⟩ e ⟨-, h2⟩
    simp only [vector.put_polys_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, by rw [h2, flat_pack _ _ _ hv, packed]⟩

@[step] theorem put_response_spec (out : alloc.vec.Vec U8) (z : IntsL) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23)
    (ho : out.val.length + 160 * b.val ≤ Usize.max) :
    vector.put_response out z b ⦃ r => bytes r.val = bytes out.val ++ packedZ b.val z.val ⦄ := by
  unfold vector.put_response vector.put_response_loop
  rw [L_val]
  let f : ℕ → ℕ := fun i => ((int z.val i + 2 ^ (b.val - 1)) % 2 ^ b.val).toNat
  have hf (x : ℤ) : (x % 2 ^ b.val).toNat < 2 ^ b.val := by
    rw [Int.toNat_lt (Int.emod_nonneg _ (by positivity))]; exact_mod_cast Int.emod_lt_of_pos x (b := 2 ^ b.val) (by positivity)
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Std.Array U8 736#usize) =>
    x.1.val.length = out.val.length + 32 * k * b.val ∧ bytes x.1.val = bytes out.val ++
      (List.range k).flatMap fun r => bitPack b.val fun j : Fin 256 => f (256 * r + j)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨o, row⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < 5 := by simpa using hi
    simp only [vector.put_response_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step with offset_spec p b hb1 hb as ⟨a, ea⟩
    have : 32 * i.val * b.val + 32 * b.val ≤ 160 * b.val := by nlinarith
    refine spec_mono (row_spec a b row o (fun o w => cont (it', o, w)) hb1 hb
      (within_one.2 fun j hj => by rw [ea j hj]; exact hf _) (by dsimp only at h1; omega)) ?_
    rintro _ ⟨o', w, rfl, l, e'⟩
    refine ⟨(o', w), rfl, by dsimp only at h1 ⊢; rw [l, h1]; ring, ?_⟩
    rw [e', h2, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton]
    congr 3; funext j
    have := j.isLt
    rw [ea j this, ep]
    simp only [f, int]
    rw [show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega]
  · rintro it it' ⟨o, row⟩ e ⟨-, h2⟩
    simp only [vector.put_response_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, h2.trans (congrArg _ (flat_pack _ 5 f fun _ _ => hf _))⟩

@[step] theorem get_polys_spec (x : Slice U8) (a : Usize) (b : U32) (v : Slice Words) (n : Usize)
    (hn : n.val ≤ v.val.length) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hl : a.val + 32 * n.val * b.val ≤ x.val.length) :
    vector.get_polys x a b v n ⦃ r => r.val.length = v.val.length ∧ Within (2 ^ b.val) n.val r.val ∧
      (∀ i < 256 * n.val, nat r.val i = field b.val ((bytes x.val).drop a.val) i) ∧ r.val.drop n.val = v.val.drop n.val ⦄ := by
  unfold vector.get_polys vector.get_polys_loop
  have hx : x.val.length ≤ Usize.max := x.property
  refine index_loop _ (fun k (s : Slice Words) => s.val.length = v.val.length ∧ s.val.drop n.val = v.val.drop n.val ∧
    ∀ r < k, ∀ j < 256, ((s.val[r]!).val[j]!).val = field b.val ((bytes x.val).drop a.val) (256 * r + j)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2, h3⟩
    simp only [vector.get_polys_loop.body, e, bind_tc_ok]
    have : 32 * i.val * b.val + 32 * b.val ≤ 32 * n.val * b.val := by nlinarith
    step with packed_len_spec i b hb1 (by omega) as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with unpack_at x a.val i.val i2 b hb1 hb (by omega) (by omega) as ⟨w, _, ew⟩
    step as ⟨t, et⟩
    refine ⟨t, rfl, by rw [et]; simpa using h1, by rw [et, Slice.set_val_eq, List.drop_set_of_lt hi, h2], fun r hr j hj => ?_⟩
    rw [et, Slice.set_val_eq]
    by_cases c : r = i.val
    · subst c
      rw [show (s.val.set i.val w)[i.val]! = w by simp_lists]; exact ew j hj
    · rw [show (s.val.set i.val w)[r]! = s.val[r]! by simp_lists]; exact h3 r (by omega) j hj
  · rintro it it' s e ⟨h1, h2, h3⟩
    simp only [vector.get_polys_loop.body, e, bind_tc_ok]
    have h (i : ℕ) (hi : i < 256 * n.val) : nat s.val i = field b.val ((bytes x.val).drop a.val) i := by
      rw [nat, h3 (i / 256) (by omega) _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    exact (spec_ok _).2 ⟨s, rfl, h1, fun i hi => by rw [h i hi]; exact Nat.mod_lt _ (by positivity), h, h2⟩

@[step] theorem get_vector_spec (x : Slice U8) (a : Usize) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23)
    (hl : a.val + 192 * b.val ≤ x.val.length) : vector.get_vector x a b ⦃ r => Within (2 ^ b.val) 6 r.val ∧
      ∀ i < 1536, nat r.val i = field b.val ((bytes x.val).drop a.val) i ⦄ := by
  unfold vector.get_vector
  rw [K_val]
  step as ⟨s, back, es, eb⟩
  have ls : s.val.length = 6 := by rw [es]; simp
  step with get_polys_spec x a b s 6#usize (by rw [ls]; simp) hb1 hb (by simp; omega) as ⟨r, h1, h2, h3, _⟩
  have : (back r).val = r.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [h1, ls]; rfl)
  rw [this]
  exact ⟨h2, h3⟩

@[step] theorem get_response_spec (x : Slice U8) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23)
    (hl : 160 * b.val ≤ x.val.length) : vector.get_response x b ⦃ z => Small (2 ^ (b.val - 1) + 1) 5 z.val ∧
      ∀ i < 1280, int z.val i = centre b.val (field b.val (bytes x.val) i) ⦄ := by
  unfold vector.get_response vector.get_response_loop
  rw [L_val]
  have hx : x.val.length ≤ Usize.max := x.property
  refine spec_mono (fill_loop _ (fun r p => ∀ j < 256, (p.val[j]!).val =
    centre b.val (field b.val (bytes x.val) (256 * r + j))) _ _ _ (by simp) (by simp) ?_ ?_) fun z h => ?_
  · intro i it it' s _ hi e _ _
    have hi' : i.val < 5 := by simpa using hi
    simp only [vector.get_response_loop.body, e, bind_tc_ok]
    have : 32 * i.val * b.val + 32 * b.val ≤ 160 * b.val := by nlinarith
    step with packed_len_spec i b hb1 (by omega) as ⟨i1, e1⟩
    step with unpack_at x 0 i.val i1 b hb1 hb (by omega) (by omega) as ⟨w, w1, ew⟩
    step with recentre_spec w b hb1 hb w1 as ⟨p, ep⟩
    step as ⟨t, et⟩
    exact ⟨p, fun j hj => by rw [ep j hj, ew j hj, List.drop_zero], by rw [et]⟩
  · intro it it' s e
    simp [vector.get_response_loop.body, e]
  · have h' (i : ℕ) (hi : i < 1280) : int z.val i = centre b.val (field b.val (bytes x.val) i) := by
      rw [int, h.1 (i / 256) (by simp) (by simp; omega) _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    refine ⟨fun i hi => ?_, h'⟩
    have lt : field b.val (bytes x.val) i < 2 ^ b.val := Nat.mod_lt _ (by positivity)
    have two : 2 ^ b.val = 2 * 2 ^ (b.val - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h' i hi, centre, show (2 : ℤ) ^ (b.val - 1) = ((2 ^ (b.val - 1) : ℕ) : ℤ) by push_cast; rfl]
    omega

end Refine.Nilas
