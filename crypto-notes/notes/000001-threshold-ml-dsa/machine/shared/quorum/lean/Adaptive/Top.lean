import Adaptive.Model
import Adaptive.JTop
import Model.AG.Main
/-! From refinement to security under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.AG Spec

/-- The solvers, from the forger advF in the typed game. -/
noncomputable def reduce (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : AdvA (Cmd XQ) Forgery)
    (z : Size) : RedA := redOf (simP K) simB W z (advF code room W A)
theorem secure_of {code room Rep} (hR : Refines code room Rep) (hB : Blind Rep) : SecureA code (reduce code room) := fun _ _ _ _ _ h =>
  bounds_of (hopsA K) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    (.of (join_le hR hB (hopsU K).count h) (by unfold Size.all; omega) (by unfold Size.all; omega) (advF_within hR h))
end Threshold.Moulin.Adaptive
