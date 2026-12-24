import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseApprove
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseJoin
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseKey
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseReshare
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseUnvouch
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseVouch
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseVouches
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_word (hR : Reach k M) (d : Drawn) (h : Party G) (x : Public) (f : Fault) (c : ℕ)
    (hx : ∀ t, x ≠ .start t ∧ x ≠ .join t) (hw : ∀ b o, x ≠ .openSigning b o) (hs : ∀ y a b n, x ≠ .step y a b n)
    (hv : ∀ y, x ≠ .disclose y) (he : ∀ y, x ≠ .abort y) : StepKeeps k N fin out last pq r M d (.ask h x f c) := by
  cases x with
  | approveKey => exact keeps_approveKey k N fin out last pq r M hR d h f c
  | approve df cm m => exact keeps_approve k N fin out last pq r M hR d h df cm m f c
  | vouch rb => exact keeps_vouch k N fin out last pq r M hR d h rb f c
  | withdraw cm m => exact keeps_withdraw k N fin out last pq r M hR d h cm m f c
  | withdrawVouch rb => exact keeps_unvouch k N fin out last pq r M hR d h rb f c
  | withdrawVouches => exact keeps_withdrawVouches k N fin out last pq r M hR d h f c
  | approveResharing df new n => exact keeps_resharing k N fin out last pq r M hR d h df new n f c
  | approveJoining df new n => exact keeps_joining k N fin out last pq r M hR d h df new n f c
  | start t => exact absurd rfl (hx t).1
  | join t => exact absurd rfl (hx t).2
  | openSigning b o => exact absurd rfl (hw b o)
  | step y a b n => exact absurd rfl (hs y a b n)
  | disclose y => exact absurd rfl (hv y)
  | abort y => exact absurd rfl (he y)
end Refine.MoulinMajorityFull
