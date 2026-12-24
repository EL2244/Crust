import Refine.MoulinMajorityFull.Proof.FieldFqBaseDot
/-! # The calls of Fq compute mod q -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

@[step] theorem fq_add_spec (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithAddFqFq.add a b ⦃ r => FqOk r ∧ fqOf r = fqOf a + fqOf b ⦄ :=
  fq_add_spec' a b ha hb
@[step] theorem fq_sub_spec (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithSubFqFq.sub a b ⦃ r => FqOk r ∧ fqOf r = fqOf a - fqOf b ⦄ :=
  fq_sub_spec' a b ha hb
@[step] theorem fq_neg_spec (a : field.Fq) (ha : FqOk a) :
    field.Fq.Insts.CoreOpsArithNegFq.neg a ⦃ r => FqOk r ∧ fqOf r = - fqOf a ⦄ :=
  fq_neg_spec' a ha
@[step] theorem fq_reduce_spec (x : U64) : field.Fq.reduce x ⦃ r => FqOk r ∧ fqOf r = (x.val : Fq) ⦄ :=
  fq_reduce_spec' x
@[step] theorem fq_mul_spec (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithMulFqFq.mul a b ⦃ r => FqOk r ∧ fqOf r = fqOf a * fqOf b ⦄ :=
  fq_mul_base a b ha hb
@[step] theorem fq_dot_spec (a b : Slice field.Fq) (ha : ∀ x ∈ a.val, FqOk x) (hb : ∀ x ∈ b.val, FqOk x)
    (hn : min a.val.length b.val.length < 2 ^ 32) :
    field.Fq.dot a b ⦃ r => FqOk r ∧ fqOf r = dotOf fqOf a.val b.val ⦄ := by
  have _ := hn
  exact fq_dot_base a b ha hb
@[step] theorem fq_pow_spec (a : field.Fq) (e : U32) (ha : FqOk a) :
    field.Fq.pow a e ⦃ r => FqOk r ∧ fqOf r = fqOf a ^ e.val ⦄ :=
  fq_pow_base a e ha
@[step] theorem fq_inv_spec (a : field.Fq) (ha : FqOk a) : field.Fq.inv a ⦃ r => FqOk r ∧ fqOf r = (fqOf a)⁻¹ ⦄ :=
  fq_inv_base a ha
@[step] theorem fq_from_i64_spec (x : I64) : field.Fq.from_i64 x ⦃ r => FqOk r ∧ fqOf r = (x.val : Fq) ⦄ :=
  fq_from_i64_base x

theorem fq_modulus : field.Fq.Insts.Moulin_majority_fullFieldScalar.MODULUS ⦃ r => r.val = q ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.MODULUS field.Q
  simp only [spec_ok]
  rfl
theorem fq_bits : (ok field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS : Result U32) ⦃ r => 2 ^ (r.val - 1) < q ∧ q < 2 ^ r.val ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS
  simp only [spec_ok]
  decide
theorem fq_zero : (ok field.Fq.Insts.Moulin_majority_fullFieldScalar.ZERO : Result field.Fq) ⦃ r => FqOk r ∧ fqOf r = 0 ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.ZERO
  simp only [spec_ok]
  exact ⟨by unfold FqOk; decide, by simp [fqOf]⟩
theorem fq_one : (ok field.Fq.Insts.Moulin_majority_fullFieldScalar.ONE : Result field.Fq) ⦃ r => FqOk r ∧ fqOf r = 1 ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.ONE
  simp only [spec_ok]
  exact ⟨by unfold FqOk; decide, by simp [fqOf]⟩
theorem fq_default : field.Fq.Insts.CoreDefaultDefault.default ⦃ r => FqOk r ∧ fqOf r = 0 ⦄ := by
  unfold field.Fq.Insts.CoreDefaultDefault.default
  simp only [spec_ok]
  exact ⟨by unfold FqOk; decide, by simp [fqOf]; rfl⟩
theorem fq_residue (x : U64) (hx : x.val < q) :
    field.Fq.Insts.Moulin_majority_fullFieldScalar.residue x ⦃ r => FqOk r ∧ fqOf r = (x.val : Fq) ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.residue
  unfold q at hx
  step*
  have e : i.val = x.val := by rw [i_post, UScalar.cast_val_eq]; simp; omega
  exact ⟨by unfold FqOk q; omega, by unfold fqOf; rw [e]⟩
theorem fq_value (a : field.Fq) (ha : FqOk a) :
    field.Fq.Insts.Moulin_majority_fullFieldScalar.value a ⦃ r => r.val = (fqOf a).val ⦄ := by
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.value
  simp only [spec_ok]
  unfold FqOk at ha
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  unfold fqOf
  rw [ZMod.val_natCast]
  simp only [q] at ha ⊢
  omega
theorem fq_eq (a b : field.Fq) : field.Fq.Insts.CoreCmpPartialEqFq.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold field.Fq.Insts.CoreCmpPartialEqFq.eq
  simp
theorem fq_ne (a b : field.Fq) : field.Fq.Insts.CoreCmpPartialEqFq.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  unfold field.Fq.Insts.CoreCmpPartialEqFq
  unfold core.cmp.PartialEq.ne.default field.Fq.Insts.CoreCmpPartialEqFq.eq
  simp

/-- The laws of the type Fq of field.rs as a scalar: on words below q, read by fqOf, its calls compute mod q. -/
def fqLaws : Laws field.Fq.Insts.Moulin_majority_fullFieldScalar q where
  val := fqOf
  good := FqOk
  inj := fun ha hb h => fqOf_inj ha hb h
  modulus := fq_modulus
  bits := fq_bits
  zero := fq_zero
  one := fq_one
  default := fq_default
  add := fun a b ha hb => fq_add_spec a b ha hb
  sub := fun a b ha hb => fq_sub_spec a b ha hb
  mul := fun a b ha hb => fq_mul_spec a b ha hb
  neg := fun a ha => fq_neg_spec a ha
  inv := fun a ha => fq_inv_spec a ha
  reduce := fun x => fq_reduce_spec x
  residue := fun x hx => fq_residue x hx
  residue_any := fun x => by
    show field.Fq.Insts.Moulin_majority_fullFieldScalar.residue x ⦃ _ => True ⦄
    unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.residue; simp [lift]
  dot := fun a b ha hb hn => fq_dot_spec a b ha hb hn
  value := fun a ha => fq_value a ha
  small := fun x => fq_from_i64_spec x
  eq := fq_eq
  ne := fq_ne
  clone := fun _ => rfl
@[simp] theorem fqLaws_val : fqLaws.val = fqOf := rfl
@[simp] theorem fqLaws_good : fqLaws.good = FqOk := rfl
end Refine.MoulinMajorityFull
