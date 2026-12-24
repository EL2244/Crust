import Refine.MoulinMajorityFull.Proof.ClaimCountedCongr
import Refine.MoulinMajorityFull.Proof.ClaimCountedRelay
import Refine.MoulinMajorityFull.Proof.ClaimCountedTop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraCount
import Refine.MoulinMajorityFull.Proof.ClaimStopsBesideSrc
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MoulinMajority.ByteMove MoulinMajority.Linking MoulinMajority.Approvals MoulinMajority.Approvals.Join MoulinMajority.OnBytes
open Common (Layer Game Nothing onBelow)
open Common.Hop (tools)
variable {G : Setup} {α β : Type}

def InvAbove (k : Kit G) (β : Type) : (above k (lastNo G β)).σ → Prop := fun s => Count.Inv s.1 ∧ ByteMove.Calm s.2.2

theorem above_stepsI (k : Kit G) (ok : k.Ok) :
    (above k (lastNo G β)).Steps ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) (InvAbove k β) (2 ^ 39) ∧
      (above k (lastNo G β)).Steps ByteMove.isOra (onBelow fun y => !Sec.isOra y) (InvAbove k β) (2 ^ 30) := by
  have mk := above_marks k (lastNo G β) ok fun _ _ => trivial
  have mv := above_moves k (lastNo G β) ok
  exact ⟨mk, fun i => ⟨(fun _ m => nomatch m), calm_init⟩,
    fun x s o i => (spends_both (mv.host x s o i.1) (mk.host x s o i)).imp fun _ _ h => ⟨h.1, h.2.2⟩,
    fun a s i => mv.last a s i.1⟩

theorem countedBy_beside0 (k : Kit G) (ok : k.Ok) (L : PlainRelay G α β) (W : ℕ) (hW : W * 2 + 3 * (2 ^ 41 + 2 ^ 6) ≤ 2 ^ 43)
    (hR1 : L.layer.Steps Move.isOra (Sum.elim Approvals.isOra fun _ => true) (fun _ => True) W)
    (hR2 : L.layer.Steps Move.isOra (onBelow fun y => !Approvals.isOra y) (fun _ => True) 2)
    (hora : ∀ x t, x.isOra = true → ∃ f : Prog Point Point.Ans x.Reply, Law.Plain (fun _ => true) f 2 ∧
      ∀ u, (besideProg k L out0 (lastNo G β)).step x u t = (·, t) <$> f) :
    (besideProg k L out0 (lastNo G β)).CountedBy (fun t => InvAbove k β t.2.2.1) := by
  obtain ⟨s1, s2⟩ := above_stepsI (β := β) k ok
  have SF := tools.steps _ _ _ _ _ _ _ _ _ _ _ _ L.layer (gatedFed k β) Move.isOra Approvals.isOra (fun _ => false) (fun _ => 2)
    (fun _ => True) _ W 2 (2 ^ 41 + 2 ^ 6) (gatedFed_profile k) hR1 hR2 (gatedFed_stepsI k (InvAbove k β) s1 s2)
  have SO := tools.steps _ _ _ _ _ _ _ _ _ _ _ _ L.layer (gatedOn k β) Move.isOra Approvals.isOra (fun _ => false) (fun _ => 2)
    (fun _ => True) _ W 2 (2 ^ 41 + 2 ^ 6) (gatedOn_profile k) hR1 hR2 (gatedOn_stepsI k (InvAbove k β) s1 s2)
  have hw : W * max 1 2 + (2 + 1) * (2 ^ 41 + 2 ^ 6) ≤ 2 ^ 43 := by simpa using hW
  refine ⟨hora, fun s => ?_, fun x u t hx ht => ?_⟩
  · have h1 := spends_mono (SO.first ()) hw
    have h2 := spends_raise _ _ h1
    have h3 := spends_popFeed (fun _ => true) _ [s] _ h2
    have h4 := spends_viaPt k L out0 (lastNo G β) _ _ (h3.imp fun r _ h => h.2.2.1)
    exact Law.spends_map.2 h4
  · have h1 := spends_mono (SF.host x (feedIn k L out0 (lastNo G β) t (List.ofFn u)) (by simp [hx])
      ⟨trivial, trivial, ht, trivial⟩) hw
    have h2 := spends_raise _ _ (h1.imp fun r _ h => h.2.2.1)
    have h3 := spends_viaPt k L out0 (lastNo G β) _ _ h2
    exact Law.spends_map.2 h3

theorem countedBy_congr (k : Kit G) (L : PlainRelay G α β) (out out' : β → D G (Bool × Win))
    (last last' : LayerOutput G β → State G → X Bool) (Inv : (besideProg k L out' last').σ → Prop)
    (hI : (besideProg k L out' last').CountedBy Inv) : (besideProg k L out last).CountedBy Inv := by
  have e1 := besideProg_step_congr k last last' L out out'
  have e2 := besideProg_first_congr k last last' L out out'
  exact ⟨fun x t hx => by rw [e1]; exact hI.ora x t hx, fun s => by rw [e2]; exact hI.first s,
    fun x u t hx ht => by rw [e1]; exact hI.step x u t hx ht⟩

def besideInv (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) : (besideProg k (relayPlain k N fin) out last).σ → Prop :=
  fun t => InvAbove k β t.2.2.1

theorem besideProg_countedBy (k : Kit G) (ok : k.Ok) (N : ℕ) (fin : α → St G → Dn G β)
    (hfin : ∀ a s, Law.Calls (fun _ => true) (fin a s) 0) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) :
    (besideProg k (relayPlain k N fin) out last).CountedBy (besideInv k N fin out last) :=
  countedBy_congr k (relayPlain k N fin) out out0 last (lastNo G β) _
    (countedBy_beside0 k ok (relayPlain k N fin) 549755813896 (by norm_num)
      ((relayPlain_layer k N fin) ▸ relay_steps_calls k N fin hfin) ((relayPlain_layer k N fin) ▸ relay_steps_msgs k N fin hfin)
      fun x t hx => counted_ora k N fin out0 (lastNo G β) x t hx)

theorem besideProg_sourcedCountedI (k : Kit G) (ok : k.Ok) (N : ℕ) (fin : α → St G → Dn G β)
    (hfin : ∀ a s, Law.Calls (fun _ => true) (fin a s) 0) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (three : ThreePops k N fin out last (besideInv k N fin out last)) :
    (besideProg k (relayPlain k N fin) out last).SourcedCounted :=
  besideProg_sourcedCounted k N fin out last ⟨_, besideProg_countedBy k ok N fin hfin out last, three⟩
end Refine.MoulinMajorityFull
