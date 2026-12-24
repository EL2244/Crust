import Refine.MoulinCore.Proof.Field.WideBaseElem
import Refine.MoulinCore.Proof.Field.WideBaseMul
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core
open Refine.Moulin.Small (F4 vals4 elem4)

def cell8 (x : Array U32 8#usize) (i : Fin 8) : U32 := x.val.get ⟨i.val, by simp [x.property]⟩

@[step] theorem f8_add_spec (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithAddF8F8.add a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a + f8Of b ⦄ := by
  exact wide_f8_add a b ha hb
@[step] theorem f8_sub_spec (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithSubF8F8.sub a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a - f8Of b ⦄ := by
  exact wide_f8_sub a b ha hb
@[step] theorem f8_mul_spec (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithMulF8F8.mul a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a * f8Of b ⦄ := by
  exact wide_f8_mul a b ha hb

/-- F4 computes in F_P[Z]/(Z^4 - 7). -/
def f4ElemLaws : ElemLaws fpLaws field.F4.Insts.Moulin_coreFieldElementFp F4 4 where
  val := f4Of
  good := F4Ok
  coords := vals4
  inj := fun ha hb h => wide_f4_inj ha hb h
  degree := by simp [field.F4.Insts.Moulin_coreFieldElementFp.DEGREE]
  zero := by
    show field.F4.Insts.Moulin_coreFieldElementFp.zero ⦃ r => F4Ok r ∧ f4Of r = 0 ⦄
    simp only [field.F4.Insts.Moulin_coreFieldElementFp.zero, spec_ok]; exact f4_ZERO
  one := by
    show field.F4.Insts.Moulin_coreFieldElementFp.one ⦃ r => F4Ok r ∧ f4Of r = 1 ⦄
    unfold field.F4.Insts.Moulin_coreFieldElementFp.one; exact f4_ONE_spec
  add := fun a b ha hb => f4_add_spec a b ha hb
  sub := fun a b ha hb => f4_sub_spec a b ha hb
  mul := fun a b ha hb => f4_mul_spec a b ha hb
  read := fun values i h hv => by
    show field.F4.Insts.Moulin_coreFieldElementFp.read values i ⦃ _ ⦄
    unfold field.F4.Insts.Moulin_coreFieldElementFp.read
    refine spec_mono (f4_at_spec values i h hv) ?_
    rintro r ⟨hr, hc⟩
    refine ⟨hr, fun c => ?_⟩
    rw [vals4_f4Of, fpLaws_val, ← hc c]
    rfl
  value := fun w c h hw => by
    show field.F4.Insts.Moulin_coreFieldElementFp.value w c ⦃ _ ⦄
    unfold field.F4.Insts.Moulin_coreFieldElementFp.value
    step*
    subst r_post
    simp only [fpLaws_good, fpLaws_val]
    exact ⟨hw ⟨c.val, h⟩, (vals4_f4Of w ⟨c.val, h⟩).symm⟩
  values := fun w hw => by
    show field.F4.Insts.Moulin_coreFieldElementFp.values w ⦃ _ ⦄
    unfold field.F4.Insts.Moulin_coreFieldElementFp.values
    simp only [spec_ok]
    have hs : (Array.to_slice w).val = w.val := by first | exact Array.to_slice_val w | simp [Array.to_slice]
    refine ⟨by rw [hs]; simp [w.property], fun c => ?_⟩
    simp only [fpLaws_good, fpLaws_val]
    have key : ∀ (l : List U64) (hl : l = w.val) (h1 : c.val < l.length),
        l[c.val] = w.val[c.val]'(by rw [← hl]; exact h1) := by
      intro l hl h1; subst hl; rfl
    rw [key _ hs]
    exact ⟨hw c, (vals4_f4Of w c).symm⟩
  eq := fun a b => f4_eq_spec a b
  clone := fun a => rfl
@[simp] theorem f4ElemLaws_val : f4ElemLaws.val = f4Of := rfl
@[simp] theorem f4ElemLaws_good : f4ElemLaws.good = F4Ok := rfl

/-- F8 computes in F_q[Z]/(Z^8 - 5). -/
def f8ElemLaws : ElemLaws fqLaws field.F8.Insts.Moulin_coreFieldElementFq Small.F8 8 where
  val := f8Of
  good := F8Ok
  coords := Small.vals8
  inj := fun ha hb h => wide_f8_inj ha hb h
  degree := by simp [field.F8.Insts.Moulin_coreFieldElementFq.DEGREE]
  zero := by
    show field.F8.Insts.Moulin_coreFieldElementFq.zero ⦃ r => F8Ok r ∧ f8Of r = 0 ⦄
    simp only [field.F8.Insts.Moulin_coreFieldElementFq.zero, spec_ok]; exact wide_f8_ZERO
  one := by
    show field.F8.Insts.Moulin_coreFieldElementFq.one ⦃ r => F8Ok r ∧ f8Of r = 1 ⦄
    simp only [field.F8.Insts.Moulin_coreFieldElementFq.one, spec_ok]; exact wide_f8_ONE
  add := fun a b ha hb => f8_add_spec a b ha hb
  sub := fun a b ha hb => f8_sub_spec a b ha hb
  mul := fun a b ha hb => f8_mul_spec a b ha hb
  read := fun values i h hv => by
    show field.F8.Insts.Moulin_coreFieldElementFq.read values i ⦃ _ ⦄
    refine spec_mono (wide_f8_read values i h) ?_
    intro r hc
    refine ⟨fun c => ?_, fun c => ?_⟩
    · show FqOk (wcell8 r c)
      rw [hc c]; exact hv _ (List.getElem_mem _)
    · rw [vals8_f8Of, fqLaws_val, ← hc c]
      rfl
  value := fun w c h hw => by
    show field.F8.Insts.Moulin_coreFieldElementFq.value w c ⦃ _ ⦄
    unfold field.F8.Insts.Moulin_coreFieldElementFq.value
    step*
    subst r_post
    simp only [fqLaws_good, fqLaws_val]
    exact ⟨hw ⟨c.val, h⟩, (vals8_f8Of w ⟨c.val, h⟩).symm⟩
  values := fun w hw => by
    show field.F8.Insts.Moulin_coreFieldElementFq.values w ⦃ _ ⦄
    unfold field.F8.Insts.Moulin_coreFieldElementFq.values
    simp only [spec_ok]
    have hs : (Array.to_slice w).val = w.val := wide_slice_val w
    refine ⟨by rw [hs]; simp [w.property], fun c => ?_⟩
    simp only [fqLaws_good, fqLaws_val]
    have key : ∀ (l : List U32) (hl : l = w.val) (h1 : c.val < l.length),
        l[c.val] = w.val[c.val]'(by rw [← hl]; exact h1) := by
      intro l hl h1; subst hl; rfl
    rw [key _ hs]
    exact ⟨hw c, (vals8_f8Of w c).symm⟩
  eq := fun a b => wide_f8_eq a b
  clone := fun a => rfl
@[simp] theorem f8ElemLaws_val : f8ElemLaws.val = f8Of := rfl
@[simp] theorem f8ElemLaws_good : f8ElemLaws.good = F8Ok := rfl

end Refine.Moulin
