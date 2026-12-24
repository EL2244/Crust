import Refine.GlazeJoined.Statement.PoolCalls
import Refine.GlazeProof.Proof.Runs
import Refine.MoulinUnaided.Proof.Rounds
/-! # The drivers of src/session.rs for a session whose steps may not end -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp P)
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Abort Left le cut
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs
variable [X : moulin_unaided.Ext] {S σ C A A' B B' : Type} (chan : S → channel.Channel) (set : S → channel.Channel → S)
  (Is : S → Chan → σ → List Field → Prop) (I : session.Session S C A B) (T : Session σ A' B') (ctx : C) (R : A → A' → Prop) (RB : B → B' → Prop)
  (stuck : Chan → σ → Landed → Prop)

/-- What a step leaves. -/
def After (ch : Chan) (r : core.result.Result session.Next Abort × S) : Except Abort (Next × Chan × σ) → Prop
  | .error a => r.1 = .Err a
  | .ok (n, ch', st') => ∃ N, r.1 = .Ok N ∧ ChannelIs (chan r.2) ch' ∧ ch'.party = ch.party ∧ Wire.Left Is I T R RB r.2 ch' st' N n
/-- As Meets, but a step of a party ends just if the text is not stuck. -/
structure Follows : Prop where
  lens : ∀ s, I.channel s = ok (chan s, set s)
  get : ∀ s c, chan (set s c) = c
  back : ∀ s, set s (chan s) = s
  keep : ∀ s ch st fs c, Is s ch st fs → Is (set s c) ch st fs ∧ Is (set s c) ch.sent st fs
  first : ∀ s ch st fs, Is s ch st fs → ch.task ≠ none → fs ≠ []
  step : ∀ s ch st L l, Is s ch st l.fields → ChannelIs (chan s) (ch.absorb calls l) → LandedIs L l → l.Formed ch →
    Runs (I.step s ctx L) (if stuck (ch.absorb calls l) st l then none else some (T.step (ch.absorb calls l) st l)) (After chan Is I T R RB ch)
  free : ∀ s ch st l, Is s ch st l.fields → ¬ ch.party → ¬ stuck (ch.absorb calls l) st l
  hand : ∀ s ch st (g : Gather) (sums : Slice U64), Is s ch st g.fields → ChannelIs (chan s) ch → g.parties = ch.parties → nats sums.val = g.products →
    ¬ ch.party → Hands g (T.handOut ch st g.products) ∧
      I.hand_out s sums ⦃ v => List.Forall₂ (fun x y => Holding x.val y) v.val (T.handOut ch st g.products) ⦄
  served : ∀ s, I.served s ctx = ok true := by intros; rfl
variable {chan set Is I T ctx R RB stuck} (m : Follows chan set Is I T ctx R RB stuck)
include m
/-- The coordinator is never stuck. -/
theorem Follows.meets : Meets chan set (fun s ch st fs => Is s ch st fs ∧ (ch.party → False)) I calls T ctx R RB where
  lens := m.lens
  get := m.get
  back := m.back
  served s _ _ _ _ _ _ := m.served s
  keep s ch st fs c h := ⟨⟨(m.keep s ch st fs c h.1).1, h.2⟩, (m.keep s ch st fs c h.1).2, h.2⟩
  first s ch st fs h := m.first s ch st fs h.1
  hand s ch st g x h := m.hand s ch st g x h.1
  step s ch st L l h hc hL hF := by
    have go := m.step s ch st L l h.1 hc hL hF
    rw [if_neg (m.free s ch st l h.1 h.2)] at go
    unfold Glaze.Runs at go
    refine spec_mono go fun r hr => ?_
    generalize T.step (ch.absorb calls l) st l = z at hr ⊢
    rcases z with _ | ⟨n, ch', st'⟩
    · exact hr
    obtain ⟨N, e, c, p, left⟩ := hr
    have no : ch'.party → False := fun q => h.2 (p ▸ q)
    refine ⟨N, e, c, p, ?_⟩
    cases N <;> cases n <;> simp only [Wire.Left] at left ⊢
    exacts [⟨left.1, left.2, no⟩, ⟨left.1, left.2.1, left.2.2, no⟩, ⟨left.1, fun q => ⟨left.2 q, no⟩⟩, left]
/-- The reply y is taken, and the step after it is stuck. -/
def Halts (stuck : Chan → σ → Landed → Prop) (st : Option (Party σ)) (y : Bytes) : Prop :=
  ∃ p ∈ st, ∃ l ch, p.ch.receive calls p.waiting y = .ok (l, ch) ∧ stuck ch p.state l
variable (w : Wide)
include w
theorem Follows.advance {s st} (h : PartyIs chan Is ⟨some s⟩ (some st)) (y : Slice U8) :
    Runs (session.advance I s ctx y) (if Halts stuck (some st) (bytes y.val) then none else some (Party.round calls T (some st) (bytes y.val))) fun r x =>
      Ends (StepIs R) r.1 x.1 ∧ ∃ b, session.goes_on r.1 = ok b ∧ PartyIs chan Is ⟨if b then some r.2 else none⟩ x.2 := by
  cases h with
  | some h =>
  obtain ⟨hc, hp, ha, hi⟩ := h
  unfold session.advance
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (receive_spec w answers hc hp ha (m.first _ _ _ _ hi) y) fun ⟨r, c⟩ hr => ?_)
  simp only [Party.round]
  rcases e : st.ch.receive calls st.waiting (bytes y.val) with a | ⟨l, ch⟩ <;> simp only [e] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, err_bind]
    rw [if_neg (by rintro ⟨_, ⟨⟩, _, _, e', -⟩; cases e.symm.trans e')]; exact Runs.ok ⟨rfl, _, rfl, .none⟩
  obtain ⟨L, hr, hL, hf, rfl, hF, hc'⟩ := hr
  obtain rfl : r = _ := hr
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind]
  have go := m.step _ _ _ L l (hf ▸ (m.keep _ _ _ _ c hi).1) ((m.get ..).symm ▸ hc') hL hF
  have same : Halts stuck (some st) (bytes y.val) ↔ stuck (st.ch.absorb calls l) st.state l :=
    ⟨by rintro ⟨_, ⟨⟩, _, _, e', q⟩; cases e.symm.trans e'; exact q, fun q => ⟨_, rfl, _, _, e, q⟩⟩
  simp only [same]
  split_ifs at go ⊢
  · unfold Glaze.Runs at go ⊢
    rw [show I.step _ ctx L = .div from go]; exact bind_tc_div _
  unfold Glaze.Runs at go
  refine Runs.some (spec_bind go fun ⟨r, s'⟩ hr => ?_)
  rcases e' : T.step (st.ch.absorb calls l) st.state l with a | ⟨n, ch', st'⟩ <;> simp only [e', After] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
  obtain ⟨N, hr, hc, hq, hl⟩ := hr
  obtain rfl : r = _ := hr
  have hp' : ch'.party := hq ▸ hp
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  cases N <;> cases n <;> simp only [Wire.Left] at hl <;> simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind (send_spec w answers hc hp' hl.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    have live : PartyIs chan Is ⟨some (set s' c')⟩ (some ⟨ch'.sent, st', _⟩) :=
      .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2).2⟩
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3
    · exact (spec_ok _).2 ⟨trivial, _, rfl, live⟩
    · exact (spec_ok _).2 ⟨h3, _, rfl, live⟩
  · refine spec_bind (send_spec w answers hc hp' hl.2.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨⟨hl.1, h3⟩, _, rfl, .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2.2).2⟩⟩
  · exact spec_bind (message_spec w answers hc hp' hl.1) fun v hv => (spec_ok _).2 ⟨hv, _, rfl, .none⟩
  · rw [if_pos hp'] at hl
    refine spec_bind hl fun ⟨r, s''⟩ hr => ?_
    cases r <;> cases e : T.atParty st' <;> simp only [e, Wire.Ends] at hr <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
theorem Follows.round (p st) (y : Slice U8) (h : PartyIs chan Is p st) :
    Runs (session.Party.round I p ctx y) (if Halts stuck st (bytes y.val) then none else some (Party.round calls T st (bytes y.val))) fun r x =>
      Ends (StepIs R) r.1 x.1 ∧ PartyIs chan Is r.2 x.2 := by
  obtain ⟨p⟩ := p
  unfold session.Party.round session.Party.served
  cases h with
  | none =>
    simp only [asks, Wire.check_eq, if_true, bind_tc_ok, Std.uncurry_apply_pair, Party.round]
    rw [if_neg (by rintro ⟨_, ⟨⟩, -⟩)]; exact Runs.ok ⟨rfl, .none⟩
  | some h =>
    simp only [m.served, asks, Wire.check_eq, if_true, bind_tc_ok, Std.uncurry_apply_pair]
    rw [← Option.map_id' (x := ite ..)]
    refine Runs.map (m.advance w (.some h) y) fun ⟨r, s⟩ _ _ ⟨h1, b, h2, h3⟩ => ?_
    simp only [Std.uncurry_apply_pair, h2, bind_tc_ok]
    cases b <;> exact (spec_ok _).2 ⟨h1, h3⟩

end Refine.GlazeJoined.Pooled.Sn
