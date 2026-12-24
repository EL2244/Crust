import Gyre.Engine.Proof.Carry
import Gyre.Engine.Proof.Theta
import Gyre.Engine.Proof.Outside
import Gyre.Engine.Proof.KeyIs
import Gyre.Engine.Proof.LuckQuantum
import Gyre.Engine.Proof.Small
/-! # The claims, from the two steps of the simulation on releases and on all other moves -/
namespace Gyre.Engine

theorem carries_of (hR : StepRelease) (hO : StepOther) : Carries := carries thetaExists hopefulFormed step_parts_twin hR hO keyIs
theorem realizes_of_carries (h : Carries) : Realizes :=
  realizes_of gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl) (toMiddle (toMiddleAll h invariant) luckBound)
end Gyre.Engine
