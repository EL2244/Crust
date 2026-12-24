import Refine.MoulinMajorityFull.Proof.FieldKp
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

def zF : field.Kp := (spec_imp_exists kp_ZERO).choose
theorem zero_eq : field.Ext.zero 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar = ok zF := (spec_imp_exists kp_ZERO).choose_spec.1
theorem zF_is : KpOk zF ∧ kpOf zF = 0 := (spec_imp_exists kp_ZERO).choose_spec.2
theorem clone_zF : (field.Ext.Insts.CoreCloneClone 8#usize 7#usize field.Fp.Insts.CoreCloneClone).clone zF = ok zF :=
  Ext.clone_eq fpLaws zF
end Refine.MoulinMajorityFull
