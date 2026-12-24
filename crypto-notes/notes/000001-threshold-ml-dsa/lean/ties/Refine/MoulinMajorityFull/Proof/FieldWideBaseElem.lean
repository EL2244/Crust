import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.FieldKpAt
open Common MoulinMajority MoulinMajority.ResharingField
open moulin_majority_full.field.Ext.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem sixteen : (16#usize).val = 16 := by simp
theorem thirtyTwo : (32#usize).val = 32 := by simp
theorem five : (((5#usize).val : ℕ) : Fq) = 5 := by simp

def kqElemLaws : ElemLaws fqLaws (Moulin_majority_fullFieldElement 16#usize 5#usize Moulin_majority_fullFieldScalar) MoulinMajority.Kq 16 :=
  Ext.laws fqLaws sixteen (by decide) (by simp) coordsq (fun x y => by rw [five]; exact Run.vals8_mul' x y)
    fun k => by rw [← map_one (algebraMap Fq MoulinMajority.Kq)]; exact Run.vals_map' 5 (by decide) 1 k
@[simp] theorem kqElemLaws_val : kqElemLaws.val = kqOf := rfl
@[simp] theorem kqElemLaws_good : kqElemLaws.good = KqOk := rfl
def lpElemLaws : ElemLaws fpLaws (Moulin_majority_fullFieldElement 16#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) KP 16 :=
  Ext.laws fpLaws sixteen (by decide) (by simp) valsP (fun x y => by rw [seven]; exact Run.valsP_mul' x y)
    fun k => by rw [← map_one (algebraMap Moulin.Fp KP)]; exact Run.vals_map' 7 (by decide) 1 k
@[simp] theorem lpElemLaws_val : lpElemLaws.val = lpOf := rfl
@[simp] theorem lpElemLaws_good : lpElemLaws.good = LpOk := rfl
set_option maxRecDepth 4000 in
def lqElemLaws : ElemLaws fqLaws (Moulin_majority_fullFieldElement 32#usize 5#usize Moulin_majority_fullFieldScalar) ResharingField.Kq 32 :=
  Ext.laws fqLaws thirtyTwo (by decide) (by simp) valsq (fun x y => by rw [five]; exact Run.valsq_mul' x y)
    fun k => by rw [← map_one (algebraMap Fq ResharingField.Kq)]; exact Run.vals_map' 5 (by decide) 1 k
@[simp] theorem lqElemLaws_val : lqElemLaws.val = lqOf := rfl
@[simp] theorem lqElemLaws_good : lqElemLaws.good = LqOk := rfl
end Refine.MoulinMajorityFull
