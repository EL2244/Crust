import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G}

def startedQ (q : SignerQ B W) (b : ℕ) (rb' : B) (c' : Chain (DutyQ B W)) (h' : Host) (a : Dig) : SignerQ B W :=
  let r := q.party.started + 1
  let m : PartyQ (DutyQ B W) B ApprovalsQ := { q.party with ready := Function.update q.party.ready b (some rb'), started := r, host := h' }
  let m := { m with waiting := Function.update m.waiting r (some (b, 1, c')) }
  { q with party := SignerQ.PartyQ.prune { m with phases := Function.update m.phases r (some a) } }

def onOf {β : Type} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (b : Lower k last) : OnState G :=
  ((b.1.1, ((), b.1.2.2)), (b.2.1.1, b.2.2))

def onlineWire {β : Type} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (X : Tables) (ch : Pick) (c : ℕ) (o : Bytes)
    (b0 : Lower k last) : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed :=
  wireAt k X ch (.sign c o) (onOf b0).1.1 ((onOf b0).1.2.2, (onOf b0).2) ⟨b0.2.1.2, 0⟩
def lowerOf {β : Type} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool}
    (z : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed) : Lower k last :=
  ((z.2.1.1, ((), z.2.1.2.1)), ((z.2.1.2.2.1, z.2.2.u), z.2.1.2.2.2))

end Refine.MoulinMajorityFull
