import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
import MoulinMajority.Proof.Approvals.Plan
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

def RealAct (X : Tables) : (x : ByteMove G) → Unit → x.Reply → Unit → Prop
  | .ora z, _, y, _ => y = X.ora z
  | .fn f, _, y, _ => y = X.call f
  | _, _, _, _ => False
def GateAct (k : Kit G) (X : Tables) :
    (y : Call G ⊕ Empty) → Hosts G → Two (Reply (G := G)) Nothing y → Hosts G → Prop
  | .inl x, d, r, d' => Approvals.Path (RealAct X) (Approvals.answer k x d) () (r, d') ()
  | .inr e, _, _, _ => e.elim
def Public.IsWord : Public → Prop
  | .start _ | .join _ | .openSigning .. | .step .. | .disclose _ | .abort _ => False
  | _ => True

end Refine.MoulinMajorityFull
