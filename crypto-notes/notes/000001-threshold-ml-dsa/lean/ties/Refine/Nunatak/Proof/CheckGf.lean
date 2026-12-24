import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Statement.Check
import Refine.Nunatak.Proof.Gf
import Refine.Mldsa.Proof.Keccak
/-! # Gf256 meets the laws of the trait Field -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust Refine.Mldsa Refine.Nunatak.Gf
open nunatak.field.Gf256.Insts.NunatakFieldFieldU8

theorem gf_of (x : nunatak.field.Gf256) : gf x = gfOf (num x) := rfl
theorem num_make (a b c d : U64) : num (Std.Array.make 4#usize [a, b, c, d]) =
    a.val + 2 ^ 64 * (b.val + 2 ^ 64 * (c.val + 2 ^ 64 * d.val)) := by
  simp [num, nats, Nat.ofDigits]
@[simp] theorem gfOf_zero : gfOf 0 = 0 := by simp [gfOf]
@[simp] theorem gfOf_one : gfOf 1 = 1 := by
  unfold gfOf
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg]; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow hb)]; decide) (by simp)]
  simp
theorem gf_one_spec : one ⦃ x => gf x = 1 ⦄ := by
  unfold one; simp [gf_of, num_make]
theorem gf_sub_spec (a b : nunatak.field.Gf256) : sub a b ⦃ x => gf x = gf a - gf b ⦄ := by
  unfold sub
  exact spec_mono (gf_add_spec a b) fun x h => by rw [h, CharTwo.sub_eq_add]
theorem gf_neg_spec (a : nunatak.field.Gf256) : neg a ⦃ x => gf x = - gf a ⦄ := by
  unfold neg; simp [CharTwo.neg_eq]
theorem gf_node_spec (i : U32) : node i ⦃ x => gf x = gfOf i.val ⦄ := by
  unfold node; step*; simp [gf_of, num_make, *]
theorem and_one (b : U8) : (b &&& 1#u8).val = b.val % 2 := by
  rw [UScalar.val_and]; exact Nat.and_one_is_mod b.val
theorem castBit (b : U8) : (ZMod.castHom (dvd_refl 2) GF) (bitOf b) = gfOf (b.val % 2) := by
  have e : bitOf b = ((b.val % 2 : ℕ) : ZMod 2) := by rw [bitOf, ZMod.natCast_mod]
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]
theorem gf_embed_spec (b : U8) : embed b ⦃ x => gf x = (ZMod.castHom (dvd_refl 2) GF) (bitOf b) ⦄ := by
  unfold embed; step*
  simp only [gf_of, num_make, castBit, i1_post, UScalar.cast_val_eq, i_post, and_one]
  congr 1
  have := Nat.mod_lt b.val (by norm_num : 2 > 0)
  simp only [UScalarTy.numBits]; norm_num; omega
theorem gf_scale_spec (a : nunatak.field.Gf256) (b : U8) :
    scale a b ⦃ x => gf x = gf a * (ZMod.castHom (dvd_refl 2) GF) (bitOf b) ⦄ := by
  unfold nunatak.field.Gf256.Insts.NunatakFieldFieldU8.scale; step*
  obtain ⟨w, x, y, z, hw⟩ := four a
  rw [castBit]
  have ci : (UScalar.cast .U64 i).val = b.val % 2 := by
    rw [UScalar.cast_val_eq, i_post, and_one]
    have := Nat.mod_lt b.val (by norm_num : 2 > 0)
    simp only [UScalarTy.numBits]; omega
  have hm : m.val = if b.val % 2 = 1 then 2 ^ 64 - 1 else 0 := by
    rw [m_post, core.num.U64.wrapping_sub_val_eq, i1_post, ci]
    rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp only [h, UScalar.size, UScalarTy.numBits] <;> norm_num
  simp only [bang] at *
  have k (u : U64) (v : U64) (e : v.val = u.val &&& m.val) : v.val = if b.val % 2 = 1 then u.val else 0 := by
    rw [e, hm]; split
    · rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt u.hBounds
    · simp
  have e₀ := k _ _ i3_post; have e₁ := k _ _ i5_post; have e₂ := k _ _ i7_post; have e₃ := k _ _ i9_post
  simp only [gf_of, num_make]
  rw [e₀, e₁, e₂, e₃, num_eq, i2_post, i4_post, i6_post, i8_post]
  simp only [hw, bang]
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]
theorem gf_is_node_spec (a : nunatak.field.Gf256) :
    is_node a ⦃ r => (r = true ↔ Nunatak.Engine.Check.IsNode gfOf (gf a)) ⦄ := by
  have iff : Nunatak.Engine.Check.IsNode gfOf (gf a) ↔ num a < 2 ^ 16 := by
    constructor
    · rintro ⟨k, hk, e⟩
      have := gfOf_inj (by omega) (num_lt a) e
      omega
    · intro h; exact ⟨num a, h, rfl⟩
  unfold is_node; step*
  have e6 : i6.val = 65536 := by have := i6_post; simp only [U64.size, UScalar.size, Nat.one_shiftLeft] at this; scalar_tac
  have e4 : i4 = 0#u64 ↔ i4.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [iff, num_eq, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, e4, UScalar.lt_equiv, e6, i4_post, UScalar.val_or,
    i2_post, UScalar.val_or]
  simp only [bang] at *
  subst_vars
  simp only [Nat.or_eq_zero_iff]
  omega
theorem gf_inv_spec (a : nunatak.field.Gf256) : inv a ⦃ x => gf x = (gf a)⁻¹ ⦄ := by
  unfold inv
  have loop : inv_loop ⟨1#u32, 255#u32⟩ a a ⦃ t => gf t = gf a ^ (2 ^ 255 - 1) ⦄ := by
    unfold inv_loop
    refine span_loop steps32 _ (fun k t => gf t = gf a ^ (2 ^ k - 1)) _ _ _ _ (by simp) ?_ ?_
    · intro i it it' t _ _ e h
      simp only [inv_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [hy, hx, h, ← pow_add, ← pow_succ]
      congr 1
      have := Nat.one_le_two_pow (n := i.val)
      rw [pow_succ]; omega
    · intro it it' t e h
      simp only [inv_loop.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, h⟩
  step with loop as ⟨t, ht⟩
  step as ⟨x, hx⟩
  rw [hx, ht, ← pow_add]
  by_cases z : gf a = 0
  · rw [z, inv_zero, zero_pow (by norm_num)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one _ z, card_GF]
    exact congrArg _ (by norm_num)
theorem gf_draw_spec (s : mldsa.keccak.Stream) (f : ℕ → Fin 256) (i : ℕ) (h : Gives s f i) :
    nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw s ⦃ x s' => gf x = fieldAt (read f i 32) 0 ∧ Gives s' f (i + 32) ⦄ := by
  unfold nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw
  have loop (b : Std.Array U8 32#usize) (s : Std.Array U64 4#usize) : draw_loop ⟨0#usize, 4#usize⟩ b s ⦃ r =>
      ∀ j < 4, (r.val[j]!).val = number (((bytes b.val).drop (8 * j)).take 8) ⦄ := by
    unfold draw_loop
    refine spec_mono (fill_loop _ (fun j v => v.val = number (((bytes b.val).drop (8 * j)).take 8)) _ _ s
      (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (by simp) hj
    · intro i it it' y _ hi e _ _
      have hi : i.val < 4 := hi
      simp only [draw_loop.body, e, bind_tc_ok]
      step*
    · intro it it' y e
      simp [draw_loop.body, e]
  step as ⟨o, back, ho, hb⟩
  step with squeeze_spec as ⟨s₁, y, hl, hy, hg⟩
  step with loop as ⟨r, hr⟩
  have l : o.val.length = 32 := by simp [ho]
  rw [l] at hl hy hg
  refine ⟨?_, hg⟩
  have e : bytes (back y).val = read f i 32 := by rw [hb, Array.from_slice_val _ _ (by simpa using hl), hy]
  have n : (read f i 32).length = 32 := by simp [Mldsa.read]
  rw [e] at hr
  rw [gf_of, num_eq, hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num), fieldAt, List.drop_zero,
    List.take_of_length_le n.le, number_split (read f i 32) 8 (by omega),
    number_split ((read f i 32).drop 8) 8 (by simp; omega), List.drop_drop,
    number_split ((read f i 32).drop (8 + 8)) 8 (by simp; omega), List.drop_drop,
    List.take_of_length_le (l := (read f i 32).drop (8 * 3)) (by simp; omega)]
  norm_num
theorem bit_and (b : U8) : bitOf (b &&& 1#u8) = bitOf b := by rw [bitOf, and_one, ZMod.natCast_mod, bitOf]
theorem bit_xor (a b : U8) : bitOf (a ^^^ b) = bitOf a + bitOf b := by
  rw [bitOf, UScalar.val_xor, ← ZMod.natCast_mod, Nat.xor_mod_two_eq, ZMod.natCast_mod, Nat.cast_add]; rfl
theorem bit_mul (a b : U8) : bitOf (a &&& b) = bitOf a * bitOf b := by
  rw [bitOf, bitOf, bitOf, UScalar.val_and, ← ZMod.natCast_mod, ← ZMod.natCast_mod a.val, ← ZMod.natCast_mod b.val]
  have := Nat.and_mod_two_pow (a := a.val) (b := b.val) (n := 1)
  rw [pow_one] at this
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one a.val with x | x <;> rcases Nat.mod_two_eq_zero_or_one b.val with y | y <;> simp [x, y]
theorem bit_val {a b : U8} (h : a.val = b.val) : bitOf a = bitOf b := by rw [bitOf, h, bitOf]

theorem wiped_then {Z α : Type} (inst : zeroize.Zeroize Z) [Clears inst] (v : alloc.vec.Vec Z) (x : α) :
    (do let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v; ok x) = ok x := by
  obtain ⟨z, hz, -⟩ := spec_imp_exists (vec_zeroize_spec inst v)
  rw [hz, bind_tc_ok]
theorem copy_words (v : alloc.vec.Vec (Std.Array U64 4#usize)) (body) (e : ∀ it o, body (it, o) = weights_loop.body v it o) (n : Usize) :
    loop body (⟨0#usize, v.len⟩, alloc.vec.Vec.with_capacity nunatak.field.Gf256 n) = ok v := by
  suffices h : loop body (⟨0#usize, v.len⟩, alloc.vec.Vec.with_capacity nunatak.field.Gf256 n) ⦃ r => r.val = v.val ⦄ by
    obtain ⟨r, a, b⟩ := spec_imp_exists h
    rw [a]; congr 1; exact alloc.vec.Vec.ext _ _ b
  refine index_loop _ (fun k (o : alloc.vec.Vec nunatak.field.Gf256) => o.val = v.val.take k) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' o hi x h
    have hi : i.val < v.val.length := by simpa using hi
    have : o.val.length = i.val := by rw [h]; simp; omega
    simp only [e, weights_loop.body, x, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, by rw [ho, h, hy, List.take_succ_eq_append_getElem hi]⟩
  · intro it it' o x h
    simp only [e, weights_loop.body, x, bind_tc_ok]
    exact .ret ⟨_, rfl, by simpa using h⟩
theorem gf_laws [nunatak.Ext] : GfLaws := by
  refine ⟨⟨⟨⟨BYTES, rfl, by simp [BYTES, gfReading]⟩, by decide, by decide⟩, fun _ _ _ _ h => gf_injective h,
    spec_mono gf_zero_spec fun _ h => ⟨trivial, h⟩, spec_mono gf_one_spec fun _ h => ⟨trivial, h⟩,
    fun a b _ _ => spec_mono (gf_add_spec a b) fun _ h => ⟨trivial, h⟩,
    fun a b _ _ => spec_mono (gf_sub_spec a b) fun _ h => ⟨trivial, h⟩, fun a _ => spec_mono (gf_neg_spec a) fun _ h => ⟨trivial, h⟩,
    fun a b _ _ => spec_mono (gf_mul_spec a b) fun _ h => ⟨trivial, h⟩, fun a _ => spec_mono (gf_inv_spec a) fun _ h => ⟨trivial, h⟩,
    fun a _ => gf_is_zero_spec a, fun i _ => spec_mono (gf_node_spec i) fun _ h => ⟨trivial, h⟩,
    fun a ha b hb h => gfOf_inj (lt_trans ha (by norm_num)) (lt_trans hb (by norm_num)) h, fun a _ => gf_is_node_spec a,
    fun _ h => absurd trivial h,
    fun b _ => spec_mono (gf_embed_spec b) fun _ h => ⟨trivial, h⟩,
    fun a b _ _ => spec_mono (gf_scale_spec a b) fun _ h => ⟨trivial, h⟩,
    fun s f i h _ => spec_mono (gf_draw_spec s f i h) fun _ h => ⟨trivial, h⟩, fun a out _ h => ?_, fun x h => ?_, fun x h => ?_,
    fun e => ?_, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨?_, fun _ => .ret trivial⟩, .ret ⟨trivial, rfl⟩, .ret ⟨trivial, rfl⟩,
    fun a b _ _ => ?_, fun a b _ _ => ?_, fun a b _ _ => ?_, fun a _ => ?_, (ZMod.castHom (dvd_refl 2) GF).injective⟩,
    fun s => bind_pure _, fun _ _ => bind_pure _, fun seed n v h => ?_, fun sid d n v h => ?_⟩
  · exact spec_mono (gf_to_bytes_spec a out h) fun _ e => e.trans (congrArg (le 32) (gfCode_gf a).symm)
  · refine spec_mono (gf_from_bytes_spec x h) ?_
    rintro _ ⟨y, rfl, e⟩
    refine ⟨congrArg some ?_, fun _ _ => trivial⟩
    show gfOf (num y) = fieldAt _ 0
    rw [e, fieldAt, List.drop_zero, List.take_of_length_le (by simpa using (show x.val.length = 32 from h).le)]
  · show from_bytes x = _
    unfold from_bytes
    exact if_pos (by simp; intro e; apply h; show x.val.length = 32; scalar_tac)
  · refine ⟨by simp [gfReading, fieldBytes], congrArg some ?_⟩
    show fieldAt (le 32 (gfCode e)) 0 = e
    rw [fieldAt, List.drop_zero, List.take_of_length_le (by simp), number_le, Nat.mod_eq_of_lt (by simpa using gfCode_lt e)]
    exact gfOf_gfCode e
  · show nunatak.field.Gf256.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
    simp [nunatak.field.Gf256.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  · show nunatak.U8.Insts.NunatakFieldScalar.add a b ⦃ x => True ∧ bitOf x = bitOf a + bitOf b ⦄
    unfold nunatak.U8.Insts.NunatakFieldScalar.add
    step as ⟨x, hx⟩
    rw [bit_and, bit_val hx, bit_xor]
  · show nunatak.U8.Insts.NunatakFieldScalar.sub a b ⦃ x => True ∧ bitOf x = bitOf a - bitOf b ⦄
    unfold nunatak.U8.Insts.NunatakFieldScalar.sub
    step as ⟨x, hx⟩
    rw [bit_and, bit_val hx, bit_xor, CharTwo.sub_eq_add]
  · show nunatak.U8.Insts.NunatakFieldScalar.mul a b ⦃ x => True ∧ bitOf x = bitOf a * bitOf b ⦄
    unfold nunatak.U8.Insts.NunatakFieldScalar.mul
    step as ⟨x, hx⟩
    rw [bit_and, bit_val hx, bit_mul]
  · show nunatak.U8.Insts.NunatakFieldScalar.is_zero a ⦃ r => r = true ↔ bitOf a = 0 ⦄
    unfold nunatak.U8.Insts.NunatakFieldScalar.is_zero
    step as ⟨x, hx⟩
    rw [and_one] at hx
    rw [bitOf, ZMod.natCast_eq_zero_iff, decide_eq_true_iff, Nat.dvd_iff_mod_eq_zero, ← hx]
    exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  · show weights seed n = _
    unfold weights weights_loop
    rw [h, bind_tc_ok]
    exact (congrArg (· >>= _) (copy_words v _ (fun _ _ => rfl) n)).trans (by rw [bind_tc_ok]; exact wiped_then _ v v)
  · show oracle_weights sid d n = _
    unfold oracle_weights oracle_weights_loop
    rw [h, bind_tc_ok]
    exact (congrArg (· >>= _) (copy_words v _ (fun _ _ => rfl) n)).trans (by rw [bind_tc_ok]; exact wiped_then _ v v)

end Refine.Nunatak.Check
