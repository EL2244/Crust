import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
import Refine.MoulinMajorityFull.Proof.CodeMath
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

def realSrc : ByteMove G → ℕ | .start .. => 2 | .reply .. => 1 | _ => 0
def dutySrc : Call G → ℕ | .inl _ => 0 | .inr r => realSrc r
def NoSrc (r : ByteMove G) : Prop := ∀ f, r = .fn f → isSource (.inr f) = false
def DutyNoSrc : Call G → Prop | .inl _ => True | .inr r => NoSrc r
end Refine.MoulinMajorityFull
