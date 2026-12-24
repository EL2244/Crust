import Refine.FlatRegistered.Proof.Same.E
import Rust.FlatVerifyRegistered.Funs.BooleanForms
/-! # The element of E outside K that the zerocheck takes -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered

/-- The generator of the field of coins. -/
abbrev twist : L := gen
theorem zk_high_of (x : Slice e.E) {v : L}
    (h : boolean.forms.dot_k x boolean.fixed.ZK_HIGH.to_slice ⦃ r => toL r = v ⦄) :
    boolean.forms.zk_high x ⦃ r => toL r = twist * v ⦄ := by
  unfold boolean.forms.zk_high boolean.fixed.TWIST
  simp only [lift, bind_tc_ok]
  step with h as ⟨u, hu⟩
  step as ⟨y, hy⟩
  step as ⟨r, hr⟩
  rw [hr, hu, hy, toK_one, map_one, one_mul]

end Refine.FlatRegistered.Code
