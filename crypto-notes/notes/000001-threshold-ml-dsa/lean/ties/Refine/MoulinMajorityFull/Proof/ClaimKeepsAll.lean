import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnline
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReply
import Refine.MoulinMajorityFull.Proof.ClaimKeepsShow
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartTop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWord
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseCommittee
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCaseSpawn
import Refine.MoulinMajorityFull.Proof.ClaimSideTop
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem keeps_ask (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) (d : Drawn) (h : Party G) (x : Public) (f : Fault) (c : ℕ) :
    StepKeepsS k N fin out last pq r M d (.ask h x f c) := by
  cases x with
  | start t => exact StepKeeps.side k N fin out last pq r M (keeps_start k N fin out last pq r M hpq hG hk hkt hw64 hR d h t false f c)
  | join t => exact StepKeeps.side k N fin out last pq r M (keeps_start k N fin out last pq r M hpq hG hk hkt hw64 hR d h t true f c)
  | openSigning b o => exact StepKeeps.side k N fin out last pq r M (keeps_online k N fin out last pq r M hpq hG hw64 hR d h b o f c)
  | step y a b n => exact keeps_reply k N fin out last pq r M hG hk hw64 hpq hR d h y a b n f c
  | disclose y => exact StepKeeps.side k N fin out last pq r M (keeps_show k N fin out last pq r M hR d h y f c)
  | abort y => exact StepKeeps.side k N fin out last pq r M (keeps_stop k N fin out last pq r M hR d h y f c)
  | _ => exact StepKeeps.side k N fin out last pq r M (keeps_word k N fin out last pq r M hR d h _ f c (by simp) (by simp) (by simp) (by simp) (by simp))

theorem keeps_step (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) (d : Drawn) (x : Move G) : StepKeepsS k N fin out last pq r M d x := by
  cases x with
  | ora z => exact StepKeeps.side k N fin out last pq r M (keeps_ora k N fin out last pq r M d z)
  | fn f => exact StepKeeps.side k N fin out last pq r M (keeps_fn k N fin out last pq r M d f)
  | committee ρ data => exact StepKeeps.side k N fin out last pq r M (keeps_committee k N fin out last pq r M hR d ρ data)
  | spawn h ro hedge c f => exact StepKeeps.side k N fin out last pq r M (keeps_spawn k N fin out last pq r M hR d h ro hedge c f)
  | ask h x f c => exact keeps_ask k N fin out last pq r M hG hk hkt hw64 hpq hR d h x f c

theorem keeps_partyQS {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop} (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64)
    (hpq : pq.Sound) (hR : Reach k M)
    (hwin : ∀ d n hist w t a, Tied k N fin out last (Tables.of k r d) pq n hist w t → Side k N fin out last pq (Tables.of k r d) w t →
      win (Tables.of k r d) a w → (fedQ k N fin out last).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (fedQ k N fin out last) win :=
  keeps_of_steps k N fin out last pq r M (keeps_step k N fin out last pq r M hG hk hkt hw64 hpq hR) hwin

theorem keeps_partyQ {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop} (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64)
    (hpq : pq.Sound) (hR : Reach k M)
    (hwin : ∀ d n hist w t a, Tied k N fin out last (Tables.of k r d) pq n hist w t → win (Tables.of k r d) a w →
      (fedQ k N fin out last).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (fedQ k N fin out last) win :=
  keeps_partyQS k N fin out last pq r M hG hk hkt hw64 hpq hR fun d n hist w t a ht _ => hwin d n hist w t a ht

theorem keeps_partyQCombined {fin1 : α → St G → Dn G (End G)} {out1 : End G → D G (Bool × Win)} {win : (g : Tables) → α → World (partyQ (G := G) pq) g → Prop} (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64)
    (hpq : pq.Sound) (hR : Reach k M)
    (hwin : ∀ d n hist w t a, Tied k N fin1 out1 (lost 0) (Tables.of k r d) pq n hist w t →
      Side k N fin1 out1 (lost 0) pq (Tables.of k r d) w t →
      win (Tables.of k r d) a w → (besideFedCombined k (relayPlain k N fin1) out1).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N fin1) out1) win :=
  keeps_of_stepsCombined k N pq r M (keeps_step k N fin1 out1 (lost 0) pq r M hG hk hkt hw64 hpq hR) hwin
end Refine.MoulinMajorityFull
