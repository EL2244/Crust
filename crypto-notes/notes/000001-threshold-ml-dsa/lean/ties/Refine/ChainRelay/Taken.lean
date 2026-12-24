import Refine.ChainRelay.Main
import Refine.ChainRelay.Proof.Taken
/-! # A translated relay takes an honest answer -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP chain_relay

/-- **An honest answer is taken**, in the specification and by the translated call receive, from each state that keeps
the invariant and awaits the answer. That such a state is reached, and that the holder answers, is not claimed. -/
def Takes : Prop := (∀ C : Spec.Conf, C.Fits → Spec.Taken C) ∧
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C D : Spec.Conf) r s t m x heard k bits now
    (p : U32) (a : Slice U8), Rep LI HI C r s → Spec.Inv C s → s.actions.length < 2 ^ 60 → Spec.Alike C D →
    Spec.readSubject m D.payload = some x → Spec.cut D t x m heard = some k → Spec.Awaits C (s.admit p.val) p.val k bits →
    a.val = (Spec.Message.fill k.digest (k.fill bits)).encode → a.val.length < 2 ^ 32 →
    core.Relay.receive LI HI r now p a ⦃ y => (toState C y).actions = s.actions ++ [.deliver p.val m] ⦄

theorem taken : Takes := ⟨fun _ f => Spec.taken f, fun w _ _ _ _ _ D r s t m x heard k bits now p a h inv ha alike hx hc awaits e hm =>
  spec_mono ((((calls_hold w).2 r s h inv ha).2.2.2.2 now).2.2 a hm |>.2 p).2.1 fun y hy => by
    rw [hy.state, e]; exact Spec.taken h.fixed.fits D t m x heard k alike hx hc s _ _ bits awaits⟩

end Refine.ChainRelay
