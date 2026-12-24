import Refine.MoulinMajorityFull.Proof.FieldFpBase3
/-! # The calls of Fp compute mod P

Each call on words in range gives a word in range with the game's value mod P. -/
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem P_eq : field.P = ok 16476570255361#u64 := P_eq'

@[step] theorem fp_add_spec (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => FpOk r ∧ fpOf r = fpOf a + fpOf b ⦄ :=
  fp_add_spec' a b ha hb
@[step] theorem fp_sub_spec (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => FpOk r ∧ fpOf r = fpOf a - fpOf b ⦄ :=
  fp_sub_spec' a b ha hb
@[step] theorem fp_neg_spec (a : field.Fp) (ha : FpOk a) :
    field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => FpOk r ∧ fpOf r = - fpOf a ⦄ :=
  fp_neg_spec' a ha
@[step] theorem fp_reduce_wide_spec (x : U128) (hx : x.val < 2 ^ 100) :
    field.Fp.reduce_wide x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ :=
  fp_reduce_wide_spec' x hx
@[step] theorem fp_mul_spec (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => FpOk r ∧ fpOf r = fpOf a * fpOf b ⦄ :=
  fp_mul_spec' a b ha hb
@[step] theorem fp_reduce_spec (x : U64) : field.Fp.reduce x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ :=
  fp_reduce_spec' x
@[step] theorem fp_reduce_sum_spec (x : U128) (hx : x.val < 2 ^ 120) :
    field.Fp.reduce_sum x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ :=
  fp_reduce_sum_spec' x hx
@[step] theorem fp_dot_spec (a b : Slice field.Fp) (ha : ∀ x ∈ a.val, FpOk x) (hb : ∀ x ∈ b.val, FpOk x)
    (hn : min a.val.length b.val.length < 2 ^ 32) :
    field.Fp.dot a b ⦃ r => FpOk r ∧ fpOf r = dotOf fpOf a.val b.val ⦄ :=
  fp_dot_spec' a b ha hb hn
@[step] theorem fp_pow_spec (a : field.Fp) (e : U64) (ha : FpOk a) :
    field.Fp.pow a e ⦃ r => FpOk r ∧ fpOf r = fpOf a ^ e.val ⦄ :=
  fp_pow_spec' a e ha
@[step] theorem fp_inv_spec (a : field.Fp) (ha : FpOk a) : field.Fp.inv a ⦃ r => FpOk r ∧ fpOf r = (fpOf a)⁻¹ ⦄ :=
  fp_inv_spec' a ha
@[step] theorem fp_from_i64_spec (x : I64) : field.Fp.from_i64 x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ :=
  fp_from_i64_spec' x
@[step] theorem fp_times_spec (a b : field.Fp) : field.Fp.times a b ⦃ r => r.val = a.val * b.val ⦄ :=
  fp_times_spec' a b

@[step] theorem fp_centred_spec (a : field.Fp) (ha : FpOk a) : field.Fp.centred a ⦃ r => r.val = (fpOf a).valMinAbs ⦄ := by
  unfold FpOk at ha
  simp only [P] at ha
  have hv : (fpOf a).val = a.val := by unfold fpOf; rw [ZMod.val_natCast_of_lt ha]
  rw [ZMod.valMinAbs_def_pos, hv]
  unfold field.Fp.centred
  step*
  have hP : P / 2 = 8238285127680 := by norm_num [P]
  have e2 : i2.val = (8238285127680 + (2 ^ 64 - a.val)) % 2 ^ 64 := by
    rw [i2_post, core.num.U64.wrapping_sub_val_eq, size64, i1_post, i_post]
  have e5 : i5.val = (a.val + (2 ^ 64 - i4.val)) % 2 ^ 64 := by
    rw [i5_post, core.num.U64.wrapping_sub_val_eq, size64]
  have e4 : i4.val = if a.val ≤ 8238285127680 then 0 else 16476570255361 := by
    split_ifs with h
    · exact i4_post (by omega)
    · rw [i4_post1 (by omega) (by rw [i3_post]), i3_post]
  rw [UScalar.hcast_val_eq, hP, e5, e4]
  simp only [IScalarTy.numBits, Int.bmod]
  split_ifs <;> push_cast <;> omega

@[step] theorem fp_value_spec (a : field.Fp) : field.Fp.value a ⦃ r => r = a ⦄ := by
  unfold field.Fp.value; simp

/-- The laws of the scalar type Fp, read by fpOf on the words below P. -/
def fpLaws : Laws field.Fp.Insts.Moulin_majority_fullFieldScalar P where
  val := fpOf
  good := FpOk
  inj := fun ha hb h => fpOf_inj ha hb h
  modulus := by
    show field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
    exact P_spec
  bits := by
    show ok field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS
    simp only [spec_ok]; decide
  zero := by
    show ok field.Fp.Insts.Moulin_majority_fullFieldScalar.ZERO ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.ZERO
    simp only [spec_ok]; unfold FpOk fpOf; simp
  one := by
    show ok field.Fp.Insts.Moulin_majority_fullFieldScalar.ONE ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.ONE
    simp only [spec_ok]; unfold FpOk fpOf; simp
  default := by
    show field.Fp.Insts.CoreDefaultDefault.default ⦃ _ ⦄
    unfold field.Fp.Insts.CoreDefaultDefault.default
    simp only [spec_ok, core.default.DefaultU64.default]
    exact ⟨show (0 : ℕ) < P by norm_num, show ((0 : ℕ) : Fp) = 0 by simp⟩
  add := fun a b ha hb => fp_add_spec a b ha hb
  sub := fun a b ha hb => fp_sub_spec a b ha hb
  mul := fun a b ha hb => fp_mul_spec a b ha hb
  neg := fun a ha => fp_neg_spec a ha
  inv := fun a ha => fp_inv_spec a ha
  reduce := fun x => fp_reduce_spec x
  residue := fun x hx => by
    show field.Fp.Insts.Moulin_majority_fullFieldScalar.residue x ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.residue
    simp only [spec_ok]; exact ⟨hx, rfl⟩
  residue_any := fun x => by
    show field.Fp.Insts.Moulin_majority_fullFieldScalar.residue x ⦃ _ => True ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.residue; simp
  dot := fun a b ha hb hn => fp_dot_spec a b ha hb hn
  value := fun a ha => by
    show field.Fp.Insts.Moulin_majority_fullFieldScalar.value a ⦃ _ ⦄
    unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.value
    simp only [spec_ok]; unfold fpOf; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  small := fun x => fp_from_i64_spec x
  eq := fun a b => by
    show field.Fp.Insts.CoreCmpPartialEqFp.eq a b ⦃ _ ⦄
    unfold field.Fp.Insts.CoreCmpPartialEqFp.eq
    simp
  ne := fun a b => by
    show core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ _ ⦄
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp [field.Fp.Insts.CoreCmpPartialEqFp.eq]
  clone := fun a => rfl
@[simp] theorem fpLaws_val : fpLaws.val = fpOf := rfl
@[simp] theorem fpLaws_good : fpLaws.good = FpOk := rfl
end Refine.MoulinMajorityFull
