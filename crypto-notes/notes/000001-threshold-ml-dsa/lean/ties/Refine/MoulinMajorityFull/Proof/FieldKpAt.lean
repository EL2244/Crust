import Refine.MoulinMajorityFull.Proof.FieldKp
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

@[step] theorem kp_at_spec (values : Slice field.Fp) (i : Usize) (hi : 8 * i.val + 8 ≤ values.val.length)
    (hv : ∀ x ∈ values.val, FpOk x) :
    field.Ext.at 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar values i ⦃ r => KpOk r ∧ ∀ c : Fin 8,
      cell4 r c = values.val[8 * i.val + c.val]'(by omega) ⦄ :=
  spec_mono (Ext.at_spec fpLaws eight values i hi) fun r h =>
    ⟨fun c => by show FpOk (Ext.cel eight r c); rw [h c]; exact hv _ (List.getElem_mem _), h⟩
end Refine.MoulinMajorityFull
