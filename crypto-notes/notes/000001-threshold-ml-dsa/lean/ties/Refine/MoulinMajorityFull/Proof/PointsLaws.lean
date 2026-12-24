import Refine.MoulinMajorityFull.Proof.Laws
import Refine.MoulinMajorityFull.Proof.PointsMath
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset

theorem dotOf_eq_weighL {F : Type} {m : ℕ} [Fact m.Prime] (val : F → ZMod m) (a b : List F) :
    dotOf val a b = weighL (a.map val) (b.map val) := by
  rw [weighL_eq]; simp [dotOf]

end Refine.MoulinMajorityFull
