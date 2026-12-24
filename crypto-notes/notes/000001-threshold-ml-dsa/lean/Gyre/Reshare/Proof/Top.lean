import Gyre.Reshare.Proof.Carry
import Gyre.Reshare.Proof.Theta
import Gyre.Reshare.Proof.Parts
import Gyre.Reshare.Proof.KeyIs
import Gyre.Reshare.Proof.Receive
import Gyre.Reshare.Proof.Formed
import Gyre.Reshare.Proof.Luck
import Gyre.Reshare.Proof.Small
import Gyre.Reshare.Proof.Core
import Gyre.Engine.Proof.Top
/-! # The claims with committees and resharing, from the step on releases -/
namespace Gyre.Reshare

theorem carries_of (hR : StepRelease) : Carries :=
  carries invariant thetaExists hopefulFormed stepParts hR stepReceive stepOther keyIs
theorem realizes_of_carries (h : Carries) : Realizes :=
  realizes_of Engine.gyreGood (Engine.opens_of Engine.gyreGood (.refl _) fun _ _ _ => rfl) (toMiddleAll h invariant) luckBound
end Gyre.Reshare
