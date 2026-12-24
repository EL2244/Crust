import Refine.MoulinMajorityFull.Proof.Laws
import Refine.MoulinMajorityFull.Proof.PointsList
import Rust.MoulinMajorityFull.Types.Shamir
import Rust.Std.DefaultsSpec
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def Goods (L : Laws I m) (l : List F) : Prop := ∀ x ∈ l, L.good x

def FitIs (L : Laws I m) (F' : shamir.Fit F) (FL : FitL (ZMod m)) : Prop :=
  F'.parties.val = FL.parties ∧ F'.opens.val = FL.opens ∧ F'.weights.val.map (fun w => w.val.map L.val) = FL.weights ∧
    (∀ w ∈ F'.weights.val, Goods L w.val) ∧ FL.opens ≤ FL.weights.length ∧ FL.weights.length ≤ FL.parties + FL.opens

end Refine.MoulinMajorityFull
