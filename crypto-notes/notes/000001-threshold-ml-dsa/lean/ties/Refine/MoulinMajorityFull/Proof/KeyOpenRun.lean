import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.FipsSpec
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.Slots
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def sent24 (t : MoulinMajority.Task G) (i : Party G) : Outgoing G OutputShares :=
  { body := fun o => { sum := cut (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues o - o .wideMask) + o .pad) } }

def OpenedKey (pk : fips.PublicKey) (mv : moved.Moved) (rec : KeyInfo) (share : OutputShares → Vals) (keep : OutputShares) : Prop :=
  PublicKeyIs pk rec.rho (X.ora (.a rec.rho)) rec.t ∧ mv.dq.val.length = 1280 ∧ 1280 ≤ mv.dw.val.length ∧
    (∀ a ∈ mv.dq.val, FqOk a) ∧ (∀ a ∈ mv.dw.val, FqOk a) ∧
    (∀ k < 1280, (share keep k).2 = (keep .tieMask k).2 + valAt fqOf mv.dq.val k + valAt fqOf mv.dw.val k) ∧
    ∀ k < 2944, (share keep k).1 = (keep .key k).1

end Refine.MoulinMajorityFull
