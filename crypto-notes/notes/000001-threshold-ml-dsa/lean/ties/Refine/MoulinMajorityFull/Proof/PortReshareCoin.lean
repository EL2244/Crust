import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldWide
open MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result moulin_majority_full

def IsLp (x : field.Lp) (v : KP) : Prop := lpElemLaws.good x ∧ lpElemLaws.val x = v
def IsLq (x : field.Lq) (v : Kq) : Prop := lqElemLaws.good x ∧ lqElemLaws.val x = v
theorem degree_eq {F : Type} (D C : Usize) (I : field.Scalar F) : field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE D C I = D := by
  simp [field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE]
end Refine.MoulinMajorityFull.Check
