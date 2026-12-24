import Refine.ChainRelay.Proof.RoundPursue
/-! One round of rule 5 in the code: the survey of the offers and the asks. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable [Ext] {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

omit [Ext] in
theorem close_spec (h : Rep LI HI C r s) (ok : Spec.Ok C s) (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.close LI HI r now w ⦃ x => Rep LI HI C x (Spec.close C s now.nanos w.val) ⦄ :=
  Round.close_spec now h ok w hw
theorem pursue_spec (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s) (ha : s.actions.length < 2 ^ 62)
    (hv : ∀ y ∈ s.peers, y.votes.length < 2 ^ 62) (w : Usize) (hw : w.val < s.wants.length) :
    core.Relay.pursue LI HI r now w ⦃ x => Rep LI HI C x (Spec.pursue C s now.nanos w.val) ⦄ :=
  Round.pursue_spec now h ok up ha hv w hw
omit [Ext] in
/-- What a round leaves as it was, and how many actions it adds at most. -/
theorem pursue_frame (f : C.Fits) (ok : Spec.Ok C s) (t w : ℕ) :
    (Spec.pursue C s t w).wants.length = s.wants.length ∧ (Spec.pursue C s t w).waiting = s.waiting ∧
    (Spec.pursue C s t w).peers.map (·.votes.length) = s.peers.map (·.votes.length) ∧
    (Spec.pursue C s t w).actions.length ≤ s.actions.length + 2 ^ 18 :=
  Round.pursue_frame f ok t w

end Refine.ChainRelay
