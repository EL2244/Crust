import Refine.MoulinMajorityFull.Proof.ClaimPopsGate
import Refine.MoulinMajorityFull.Proof.ClaimPopsRelay
import Refine.MoulinMajorityFull.Proof.ClaimPopsWire
import Refine.MoulinMajorityFull.Proof.ClaimSourced
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem besideOn_src (k : Kit G) (ok : k.Ok) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) :
    HostW (besideOn k (relayPlain k N fin) out last).host (fun x : Move G => x.isOra = false) (fun _ => True) (fun _ => 3)
      (liftW (liftW fun z => (liftM (cSR k) z).toNat)) := by
  have hOB := onBytes_src k ok last
  have hGO := wspends_comp (approvalLayer k out) (onBytesFed k last) (wspends_inner _ _ hOB) fun y d hy => gate_src k out y hy d
  exact wspends_comp (relayPlain k N fin).layer _ (wspends_inner _ _ hGO) fun x t hx => relay_src k N fin x hx t

theorem threePops (k : Kit G) (ok : k.Ok) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (Inv : Beside k N fin out last → Prop) :
    ThreePops k N fin out last Inv := by
  intro x u t hx _
  have h0 := besideOn_src k ok N fin out last x (feedIn k (relayPlain k N fin) out last t (List.ofFn u)) hx trivial
  refine calls_of_wspends (w := fun z : Point => (isSource z).toNat) (fun _ => le_rfl) (P := fun _ _ => True) ?_
  refine (wspends_map).2 ?_
  have h1 := wspends_raise _ h0
  have h2 := wspends_via (w' := fun z : Point => (isSource z).toNat) (ptOf k (relayPlain k N fin) out last)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl)
    (toPoint k (relayPlain k N fin) out last)
    (fun z => by rcases z with e | e | (e | e | z) | f | e <;> first | exact e.elim | rfl) _ h1
  exact WSpends.imp h2 fun _ _ _ => trivial
end Refine.MoulinMajorityFull
