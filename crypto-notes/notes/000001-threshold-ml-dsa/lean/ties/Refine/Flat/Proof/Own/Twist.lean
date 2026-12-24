import Refine.Flat.Proof.Same.E
import Rust.FlatVerify.Funs.BooleanForms
/-! # The element of E outside K that the zerocheck takes -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify

/-- The generator of the field of coins. -/
abbrev twist : L := algebraMap Fields.E2 Fields.E4 Fields.U
theorem zk_high_of (x : Slice e.E) {v : L}
    (h : boolean.forms.dot_k x boolean.fixed.ZK_HIGH.to_slice ⦃ r => toL r = v ⦄) :
    boolean.forms.zk_high x ⦃ r => toL r = twist * v ⦄ := by
  have e : toL boolean.fixed.TWIST = twist := by
    rw [toL_toE4, show twist = Fields.u from AdjoinRoot.lift_root Fields.eval₂_u]
    unfold boolean.fixed.TWIST
    rfl
  unfold boolean.forms.zk_high
  simp only [lift, bind_tc_ok]
  step with h as ⟨u, hu⟩
  step as ⟨r, hr⟩
  rw [hr, hu, e]

end Refine.Flat.Code
