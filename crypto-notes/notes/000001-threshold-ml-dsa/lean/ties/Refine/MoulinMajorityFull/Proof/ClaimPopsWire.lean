import Refine.MoulinMajorityFull.Proof.ClaimPopsBase
import Refine.MoulinMajorityFull.Proof.ClaimPopsSafe
import Refine.MoulinMajorityFull.Proof.ClaimPopsVault
import Refine.MoulinMajorityFull.Proof.ClaimPopsWireAct
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem onBytes_src (k : Kit G) (ok : k.Ok) (last : Approvals.LayerOutput G β → State G → Moulin.Proof.Box.X Bool) :
    HostW (onBytesFed k last).host NoSrc (fun _ => True) realSrc fun z => (liftM (cSR k) z).toNat := by
  intro x s hx _
  refine wspends_of_calls (c := liftM (cSR k)) (fun _ => le_rfl) ?_
  refine Law.calls_map.2 ?_
  exact ss_serve k ((above k last).host x s.1) (realSrc x) none s.2
    (ss_map _ _ (vc_serve_of last (Wires.answer k x s.1.1) (realSrc x) none s.1.2 (wire_ssv' k ok x hx s.1.1)))
    fun c e => by cases e
end Refine.MoulinMajorityFull
