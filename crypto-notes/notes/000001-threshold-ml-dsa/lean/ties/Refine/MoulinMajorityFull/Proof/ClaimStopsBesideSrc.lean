import Refine.MoulinMajorityFull.Proof.ClaimSourced
import Refine.MoulinMajorityFull.Proof.ClaimStopsSharp
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
variable {G : Setup} {α β : Type}

theorem besideProg_sourcedCounted (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool)
    (h : ∃ Inv, (besideProg k (relayPlain k N fin) out last).CountedBy Inv ∧ ThreePops k N fin out last Inv) :
    (besideProg k (relayPlain k N fin) out last).SourcedCounted :=
  h.elim fun Inv h => ⟨srcB k N fin out last, Inv, h.1, besideProg_sourced k N fin out last Inv h.2⟩
end Refine.MoulinMajorityFull
