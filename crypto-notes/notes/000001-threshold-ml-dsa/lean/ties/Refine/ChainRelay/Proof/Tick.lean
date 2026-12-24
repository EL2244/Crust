import Refine.ChainRelay.Proof.Round
import Refine.ChainRelay.Proof.TickLoops
/-! Rule 4 and the passing of time in the code. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable [Ext] {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem tick_spec (h : Rep LI HI C r s) (ok : Spec.Ok C s) (up : Spec.Rising s) (ha : s.actions.length < 2 ^ 60)
    (hs : s.wants.length ≤ 2 ^ 33) (hw : s.waiting.length ≤ 2 ^ 48) (hv : (s.peers.map (·.votes.length)).sum ≤ 2 ^ 48) :
    core.Relay.tick LI HI r now ⦃ x => Rep LI HI C x (Spec.tick C s now.nanos) ⦄ :=
  Round.tick_spec now h ok up ha hs hw hv

end Refine.ChainRelay
