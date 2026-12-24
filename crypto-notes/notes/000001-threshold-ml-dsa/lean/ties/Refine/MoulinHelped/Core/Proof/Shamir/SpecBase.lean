import Refine.MoulinHelped.Core.Proof.Shamir.List
/-! # How a Fit of the code is read -/
noncomputable section
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

/-- The code's Fit holds the weights of FL. -/
def FitIs (L : Laws I m) (F' : shamir.Fit F) (FL : FitL (ZMod m)) : Prop :=
  F'.parties.val = FL.parties ∧ F'.opens.val = FL.opens ∧ F'.weights.val.map (fun w => w.val.map L.val) = FL.weights ∧
    (∀ w ∈ F'.weights.val, Goods L w.val) ∧ FL.opens ≤ FL.weights.length ∧ FL.weights.length ≤ FL.parties + FL.opens

end Refine.Helped
