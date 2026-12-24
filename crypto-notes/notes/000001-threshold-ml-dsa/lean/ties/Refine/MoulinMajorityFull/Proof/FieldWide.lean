import Refine.MoulinMajorityFull.Proof.FieldWideBaseElem
open moulin_majority_full.field
open moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

@[step] theorem kq_add_spec (a b : Kq) (ha : KqOk a) (hb : KqOk b) :
    field.Ext.Insts.CoreOpsArithAddExtExt.add Moulin_majority_fullFieldScalar a b ⦃ r => KqOk r ∧ kqOf r = kqOf a + kqOf b ⦄ := kqElemLaws.add a b ha hb
@[step] theorem kq_sub_spec (a b : Kq) (ha : KqOk a) (hb : KqOk b) :
    field.Ext.Insts.CoreOpsArithSubExtExt.sub Moulin_majority_fullFieldScalar a b ⦃ r => KqOk r ∧ kqOf r = kqOf a - kqOf b ⦄ := kqElemLaws.sub a b ha hb
@[step] theorem kq_mul_spec (a b : Kq) (ha : KqOk a) (hb : KqOk b) :
    field.Ext.Insts.CoreOpsArithMulExtExt.mul Moulin_majority_fullFieldScalar a b ⦃ r => KqOk r ∧ kqOf r = kqOf a * kqOf b ⦄ := kqElemLaws.mul a b ha hb
end Refine.MoulinMajorityFull
