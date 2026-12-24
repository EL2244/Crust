import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.PartyWords
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

def withdrawn (d : Hosts G) (h : Party G) (m : Bytes) : Hosts G :=
  { d with approved := d.approved.filter fun x => ¬ (x.1 = h ∧ (x.2.2 = m ∨ m = [255] ∧ x.2.2.take 1 = m)) }

def Marked (X : Tables) (q : SignerQ B W) (m : Bytes) (a : Dig) : Prop :=
  ∃ n a' v, q.messages a' = some (n, v) ∧ a = Words.approval X n m

def Vouched (X : Tables) (q : SignerQ B W) (a : Dig) : Prop :=
  ∃ n a' hv, q.messages a' = some (n, some hv) ∧ a = Words.approval X n hv

end Refine.MoulinMajorityFull
