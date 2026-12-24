import Refine.MoulinUnaided.Proof.Mac
/-! # The trait Scalar, which serves both fields, and the values that rows carry -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- The instance I of the trait computes modulo m on least residues. -/
structure ScalarLaws {ty : UScalarTy} (I : moulin_core.field.Scalar (UScalar ty)) (m : ℕ) : Prop where
  modulus : I.MODULUS ⦃ r => r.val = m ⦄
  zero : I.ZERO ⦃ r => Word r (0 : ZMod m) ⦄
  add : ∀ {a b} {x y : ZMod m}, Word a x → Word b y → I.coreopsarithAddInst.add a b ⦃ r => Word r (x + y) ⦄
  sub : ∀ {a b} {x y : ZMod m}, Word a x → Word b y → I.coreopsarithSubInst.sub a b ⦃ r => Word r (x - y) ⦄
  mul : ∀ {a b} {x y : ZMod m}, Word a x → Word b y → I.coreopsarithMulInst.mul a b ⦃ r => Word r (x * y) ⦄
  eq : ∀ a b, I.corecmpPartialEqInst.eq a b = ok (decide (a = b))
  reduce : ∀ v, I.reduce v ⦃ r => Word r (v.val : ZMod m) ⦄
  small : ∀ v, I.small v ⦃ r => Word r (v.val : ZMod m) ⦄
  clone : ∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a

theorem p_spec : moulin_core.field.P ⦃ r => r.val = Moulin.P ⦄ := by
  unfold moulin_core.field.P moulin_core.field.Q
  step*
theorem laws_p : ScalarLaws moulin_core.field.Fp.Insts.Moulin_coreFieldScalar Moulin.P where
  modulus := by
    show moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS ⦃ _ ⦄
    unfold moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
    exact p_spec
  zero := (spec_ok _).2 (by unfold moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.ZERO; rfl)
  add := fp_add
  sub := fp_sub
  mul := fp_mul
  eq _ _ := rfl
  reduce := fp_reduce
  small := fp_from_i64
  clone _ := rfl
theorem laws_q : ScalarLaws moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q where
  modulus := by
    show moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.MODULUS ⦃ _ ⦄
    unfold moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.MODULUS moulin_core.field.Q
    exact (spec_ok _).2 rfl
  zero := (spec_ok _).2 (by unfold moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.ZERO; rfl)
  add := fq_add
  sub := fq_sub
  mul := fq_mul
  eq _ _ := rfl
  reduce := fq_reduce
  small := fq_from_i64
  clone _ := rfl

variable {n w : ℕ} {first : Bool} {S : RowsOf n w}
theorem rows_tie {R} (h : Stores R first S) {r k : Usize} (hr : r.val < n) (hk : k.val < w) :
    mac.Rows.tie R r k ⦃ m => Word m (S.tie ⟨r, hr⟩ ⟨k, hk⟩) ⦄ := by
  have lt := flat_lt hr hk
  have le := h.size_le
  unfold mac.Rows.tie
  refine spec_bind (Usize.mul_spec (by rw [h.width]; omega)) fun i hi => ?_
  rw [h.width] at hi
  refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
  exact spec_mono (h.ties.upto.vec_index (i := j) (by omega)) fun m hm => hm.congr (flat_eq _ _ _ _ (by rw [hj, hi]))
variable [X : Ext]
theorem rows_value {R} (h : Stores R first S) {r k : Usize} (hr : r.val < n) (hk : k.val < w) :
    mac.Rows.value R r k ⦃ m => Word m (S.mask ⟨r, hr⟩ ⟨k, hk⟩ + if first then S.tie ⟨r, hr⟩ ⟨k, hk⟩ else 0) ⦄ := by
  unfold mac.Rows.value
  refine spec_bind (rows_mask h hr hk) fun a ha => ?_
  refine spec_bind (rows_tie h hr hk) fun b hb => ?_
  refine spec_bind (fp_mul h.one_word hb) fun c hc => ?_
  exact spec_mono (fp_add ha hc) fun d hd => hd.congr (by cases first <;> simp)
end Refine.MoulinUnaided
