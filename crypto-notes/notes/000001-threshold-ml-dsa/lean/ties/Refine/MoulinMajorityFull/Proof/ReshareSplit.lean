import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.KeyOpenHead
import Refine.MoulinMajorityFull.Proof.StreamKept
import MoulinMajority.Proof.Packed.Base
open MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} (t : MoulinMajority.Task G) (i : Party G)

def reshareHeld (o : OutputShares) : Vals := if i ∈ t.parties then cat (2944, 1280) (o .key) (o .blind) else o .keyMask
def reshareEarly : PostCommit G (Broadcast G × (KP × ResharingField.Kq)) := do
  let (d, _) ← exchange { body := fun o => { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • reshareHeld t i o + o .pad) else 0 } }
  let r := ResharingField.wide ((← fitted t.parties t.f (← listing i t.parties t.parties (· .checkCoin))) 0)
  pure (d, r)
def reshareLate (key : KeyInfo) (ρ no : ℕ) (d : Broadcast G) (r : KP × ResharingField.Kq) : PostCommit G Unit := do
  let l ← listing i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers) fun o => ResharingField.fitSum (2944, 1280) r (reshareHeld t i o)
  require (i ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d.sum))
  storing t.receivers { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + d.sum)

theorem resharing_split (key : KeyInfo) (ρ no : ℕ) : resharing t i key ρ no = reshareEarly t i >>= fun x => reshareLate t i key ρ no x.1 x.2 := by
  unfold resharing reshareEarly reshareLate reshareHeld
  simp only [flow_bind_assoc, flow_pure_bind]
end Refine.MoulinMajorityFull
