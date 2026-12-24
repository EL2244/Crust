import Refine.ChainRelay.Proof.Layout
import Refine.ChainRelay.Proof.Tick
import Refine.ChainRelay.Proof.Sourced
import Refine.ChainRelay.Proof.Once
import Refine.ChainRelay.Proof.Priced
import Refine.ChainRelay.Proof.Stored
import Refine.ChainRelay.Proof.Floored
import Refine.ChainRelay.Proof.Ordered
import Refine.ChainRelay.Proof.Exact
/-! # The claims on chain-relay -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay

section
variable [Ext] {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf}

theorem calls_hold (w : Within) : Calls LI HI C := ⟨fun _ _ _ _ _ _ _ => new_spec, fun _ _ h inv ha =>
  have ⟨a, b, c, d, e, f⟩ := inv.sizes h.fixed.fits
  ⟨take_spec h, take_counts_spec h, wake_spec h, stored_spec h, fun now =>
    ⟨tick_spec now h inv.1 inv.rising ha a b c, block_spec now h inv.1, fun m hm =>
      ⟨broadcast_spec now h inv.1 inv.rising (by omega) (by omega) (by omega) m hm, fun p =>
        ⟨vote_spec now w h inv.1 p (by have := (f p.val).1; omega) m hm,
          receive_spec now h inv.1 inv.rising (by omega) (by omega) (by omega) p (by have := (f p.val).2; omega) m hm,
          unplayed_spec now h p m⟩⟩⟩⟩⟩

theorem make_spec (w : Within) {r s} (h : Rep LI HI C r s) (inv : Spec.Inv C s) (ha : s.actions = []) (c : Call)
    (hc : c.event.Small) : c.make LI HI r ⦃ x => Rep LI HI C x (Spec.step C s c.event) ⦄ := by
  obtain ⟨-, counts, -, -, rest⟩ := (calls_hold w).2 r s h inv (by simp [ha])
  cases c with
  | broadcast now m => exact spec_bind ((rest now).2.2 m hc).1 fun x hx => (spec_ok _).2 hx.2
  | vote now p m => exact (((rest now).2.2 m hc.2).2 p).1
  | receive now p m => exact (((rest now).2.2 m hc.2).2 p).2.1
  | unplayed now p m => exact (((rest now).2.2 m hc.2).2 p).2.2
  | block now p b => exact (rest now).2.1 p b
  | tick now => exact (rest now).1
  | counts => exact spec_bind counts fun x hx => (spec_ok _).2 hx.2

theorem play_spec (w : Within) : ∀ (calls : List Call) {r s} (out : List Spec.Action), Rep LI HI C r s → Spec.Inv C s →
    s.actions = [] → (∀ c ∈ calls, c.event.Small) →
    let y := (calls.map (·.event)).foldl (fun (x : Spec.State × List Spec.Action) e =>
      ({ Spec.step C x.1 e with actions := [] }, x.2 ++ (Spec.step C x.1 e).actions)) (s, out)
    play LI HI calls r ⦃ x => Rep LI HI C x.1 y.1 ∧ out ++ x.2.map toAction = y.2 ⦄
  | [], _, _, _, h, _, _, _ => (spec_ok _).2 ⟨h, by simp⟩
  | c :: rest, r, s, out, h, inv, ha, small => by
    have hc := small c (by simp)
    refine spec_bind (make_spec w h inv ha c hc) fun r₁ h₁ => spec_bind (take_spec h₁) fun ⟨acts, r₂⟩ ⟨e, h₂⟩ => ?_
    refine spec_bind (play_spec w rest (out ++ (Spec.step C s c.event).actions) h₂
      ((inv.step h.fixed.fits hc).actions []) rfl fun d hd => small d (by simp [hd])) fun ⟨r₃, more⟩ ⟨h₃, e₃⟩ => ?_
    exact (spec_ok _).2 ⟨h₃, by rw [List.map_append, e, ← List.append_assoc]; exact e₃⟩
end

theorem refines : Claim := fun hw => ⟨wire_holds hw, layouts_hold hw, Spec.codes, fun w _ _ _ _ _ => calls_hold w⟩

theorem runs : Runs := fun w _ _ LI HI C calls small _ _ _ _ _ _ _ fixed => by
  have f := fixed.fits
  have sm : ∀ e ∈ calls.map (·.event), e.Small := fun e he => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he; exact small c hc
  refine spec_bind (new_spec fixed) fun r h => spec_mono (play_spec w calls [] h (Spec.inv_start f) rfl small) ?_
  rintro x ⟨hr, ho⟩
  have hr : Rep LI HI C x.1 (Spec.run C (calls.map (·.event))).1 := hr
  have ho : x.2.map toAction = (Spec.run C (calls.map (·.event))).2 := ho
  refine ⟨hr, ho, ?_⟩
  rw [hr.state, ho]
  exact ⟨Spec.inv_run f sm, Spec.stored_run f sm, Spec.sourced f sm, Spec.announces f sm, Spec.once f sm, Spec.priced f sm,
    Spec.floored f sm, Spec.ordered f sm⟩

/-- A run of the code that returns has the properties of the specification's run. -/
theorem Plays.holds [Ext] (w : Within) {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C calls s out}
    (small : ∀ c ∈ calls, c.event.Small) (h : Plays LI HI C calls s out) :
    C.Fits ∧ Spec.Holds C (calls.map (·.event)) s out := by
  obtain ⟨_, _, _, _, _, _, _, r₀, r, acts, fixed, e₀, e, rep, rfl⟩ := h
  have := runs w LI HI C calls small _ _ _ _ _ _ _ fixed
  simp only [e₀, bind_tc_ok, e, spec_ok] at this
  exact ⟨fixed.fits, rep.state ▸ this.2.2⟩

theorem queues : Queues := fun w _ _ _ _ _ _ _ _ small h => by
  obtain ⟨f, -, -, -, -, -, priced, -, ordered⟩ := h.holds w small
  refine ⟨priced.1.trans (by rw [ordered.1, Spec.turns, List.filterMap_flatMap]), Spec.queues f fun e he => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he; exact small c hc

theorem origin : Origin := fun w _ _ _ _ _ _ _ _ p _ small h runs =>
  Spec.given (h.holds w small).1 (h.holds w small).2.2.2.1 (fun _ hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨sm, alike, _, play⟩ := runs y hy
    exact ⟨alike, (play.holds w sm).2.2.2.2.1⟩) p

end Refine.ChainRelay
