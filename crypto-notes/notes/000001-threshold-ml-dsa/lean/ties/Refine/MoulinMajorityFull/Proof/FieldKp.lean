import Refine.MoulinMajorityFull.Proof.FieldExtLaws
import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldKpBaseDefs
import Refine.MoulinMajorityFull.Proof.FieldNames
open Moulin MoulinMajority MoulinMajority.Check moulin_majority_full.field
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem eight : (8#usize).val = 8 := by simp
theorem seven : (((7#usize).val : ℕ) : Moulin.Fp) = 7 := by simp
theorem kp_ext {x y : Check.Kp} (h : ∀ i, Check.coords x i = Check.coords y i) : x = y := Check.coords.injective (funext h)
theorem kp_vals (x : field.Kp) (i : Fin 8) : Check.coords (kpOf x) i = fpOf (cell4 x i) := coords_kpOf x i
theorem kp_alg (x : Moulin.Fp) (k : Fin 8) : Check.coords (algebraMap Moulin.Fp Check.Kp x) k = if k = 0 then x else 0 := Run.vals_map' 7 (by decide) x k

def kpElemLaws : ElemLaws fpLaws (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize Moulin_majority_fullFieldScalar) Check.Kp 8 :=
  Ext.laws fpLaws eight (by decide) (by simp) Check.coords (fun x y => by rw [seven]; exact Run.vals4_mul' x y)
    fun k => by rw [← map_one (algebraMap Moulin.Fp Check.Kp), kp_alg]
@[simp] theorem kpElemLaws_val : kpElemLaws.val = kpOf := rfl
@[simp] theorem kpElemLaws_good : kpElemLaws.good = KpOk := rfl
theorem kp_cells {a : field.Kp} (ha : KpOk a) : Ext.Cells fpLaws eight a (Check.coords (kpOf a)) := Ext.cells_of fpLaws eight Check.coords ha
theorem kp_of_cells {a : field.Kp} {y : Check.Kp} (h : Ext.Cells fpLaws eight a (Check.coords y)) : KpOk a ∧ kpOf a = y := Ext.of_cells fpLaws eight Check.coords h
theorem wide_kp_inj {a b : field.Kp} (ha : KpOk a) (hb : KpOk b) (h : kpOf a = kpOf b) : a = b := kpElemLaws.inj ha hb h

@[step] theorem kp_ZERO : field.Ext.zero 8#usize 7#usize Moulin_majority_fullFieldScalar ⦃ r => KpOk r ∧ kpOf r = 0 ⦄ := kpElemLaws.zero
@[step] theorem kp_of_spec (x : field.Fp) (hx : FpOk x) :
    field.Ext.of 8#usize 7#usize Moulin_majority_fullFieldScalar x ⦃ r => KpOk r ∧ kpOf r = algebraMap Moulin.Fp Check.Kp (fpOf x) ⦄ :=
  spec_mono (Ext.of_spec fpLaws eight x hx) fun _ h => kp_of_cells fun i => by rw [kp_alg]; exact h i
@[step] theorem kp_add_spec (a b : field.Kp) (ha : KpOk a) (hb : KpOk b) :
    field.Ext.Insts.CoreOpsArithAddExtExt.add Moulin_majority_fullFieldScalar a b ⦃ r => KpOk r ∧ kpOf r = kpOf a + kpOf b ⦄ := kpElemLaws.add a b ha hb
@[step] theorem kp_sub_spec (a b : field.Kp) (ha : KpOk a) (hb : KpOk b) :
    field.Ext.Insts.CoreOpsArithSubExtExt.sub Moulin_majority_fullFieldScalar a b ⦃ r => KpOk r ∧ kpOf r = kpOf a - kpOf b ⦄ := kpElemLaws.sub a b ha hb
@[step] theorem kp_scale_spec (a : field.Kp) (x : field.Fp) (ha : KpOk a) (hx : FpOk x) :
    field.Ext.scale Moulin_majority_fullFieldScalar a x ⦃ r => KpOk r ∧ kpOf r = fpOf x • kpOf a ⦄ :=
  spec_mono (Ext.scale_spec fpLaws eight a x (kp_cells ha) hx) fun _ h => kp_of_cells (by rwa [map_smul])
@[step] theorem kp_matrix_spec (a : field.Kp) (ha : KpOk a) :
    field.Ext.matrix Moulin_majority_fullFieldScalar a ⦃ m => ∀ c s, FpOk (cell44 m c s) ∧ fpOf (cell44 m c s) = matrixOf (Check.coords (kpOf a)) c s ⦄ :=
  spec_mono (Ext.matrix_spec fpLaws eight (by decide) (by simp) a (kp_cells ha)) fun _ h c s => by
    have := h c s; rw [seven] at this; exact this
@[step] theorem kp_under_spec (b : field.Kp) (m : Array (Array U64 8#usize) 8#usize) (hb : KpOk b)
    (hm : ∀ c s, FpOk (cell44 m c s)) :
    field.Ext.under Moulin_majority_fullFieldScalar b m ⦃ r => KpOk r ∧ ∀ c, Check.coords (kpOf r) c = ∑ s, fpOf (cell44 m c s) * Check.coords (kpOf b) s ⦄ :=
  spec_mono (Ext.under_spec fpLaws eight (by decide) b m (w := fun c s => fpOf (cell44 m c s)) (kp_cells hb) fun c s => ⟨hm c s, rfl⟩)
    fun r h => ⟨fun i => (h i).1, fun c => (kp_vals r c).trans (h c).2⟩
@[step] theorem kp_mul_spec (a b : field.Kp) (ha : KpOk a) (hb : KpOk b) :
    field.Ext.Insts.CoreOpsArithMulExtExt.mul Moulin_majority_fullFieldScalar a b ⦃ r => KpOk r ∧ kpOf r = kpOf a * kpOf b ⦄ := kpElemLaws.mul a b ha hb
theorem kp_matrix_sum (x y : Fin 8 → Moulin.Fp) (c : Fin 8) : ∑ s, matrixOf x c s * y s = Run.mul4' x y c := Ext.row_sum 7 x y c
@[step] theorem kp_eq_spec (a b : field.Kp) :
    field.Ext.Insts.CoreCmpPartialEqExt.eq field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => (r = true ↔ a = b) ⦄ := Ext.eq_spec fpLaws a b
@[step] theorem kp_ne_spec (a b : field.Kp) :
    (field.Ext.Insts.CoreCmpPartialEqExt 8#usize 7#usize field.Fp.Insts.CoreCmpPartialEqFp).ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := Ext.ne_spec fpLaws a b
end Refine.MoulinMajorityFull
