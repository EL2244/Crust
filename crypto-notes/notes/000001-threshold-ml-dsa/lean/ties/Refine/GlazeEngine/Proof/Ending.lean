import Refine.GlazeEngine.Statement.Calls
import Refine.GlazeProof.Proof.Runs
import Refine.MoulinUnaided.Proof.Rounds
/-! # The driver of a party whose last call may not end -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs Runs)
open Refine.Mldsa (read)
variable [X : moulin_unaided.Ext] {S σ C A A' B B' : Type} {chan : S → channel.Channel} {set : S → channel.Channel → S}
  {Is : S → Chan → σ → List Field → Prop} (I : session.Session S C A B) (T : Session σ A' B') {ctx : C} (R : A → A' → Prop) (stuck : A' → Prop)
  {RB : B → B' → Prop}

/-- The session and its text, where a party ends with its last state. -/
abbrev halted : session.Session S C S B := { I with party_result := fun s => ok (.Ok s, s) }
abbrev haltedText : Session σ σ B' := { T with atParty := .ok }
/-- From the last state, the party's result ends unless the text is stuck. -/
def Results (s : S) (st : σ) : Prop :=
  Runs (I.party_result s) (if ∃ a, T.atParty st = .ok a ∧ stuck a then none else some (T.atParty st)) fun r x => Ends R r.1 x
/-- The step of the text, unless it ends on a stuck result. -/
def unstuck (x : Except Abort (Step A') × Option (Party σ)) : Option (Except Abort (Step A') × Option (Party σ)) :=
  if ∃ a, x.1 = .ok (.done a) ∧ stuck a then none else some x
omit X in
theorem runs_then {α β γ : Type} {x : Result α} {f : α → Result γ} {s : Option β} {Q : α → β → Prop} {Q' : γ → β → Prop}
    (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → f a ⦃ r => Q' r y ⦄) : Runs (x >>= f) s Q' := by
  rw [← Option.map_id' (x := s)]; exact Runs.map h h'
variable {I T R stuck} (w : Wide) (m : Meets chan set Is (halted I) calls (haltedText T) ctx (Results I T R stuck) RB)
include w m
theorem advance_runs {s st} (h : PartyIs chan Is ⟨some s⟩ (some st)) (y : Slice U8) :
    Runs (session.advance I s ctx y) (unstuck stuck (Party.round calls T (some st) (bytes y.val))) fun r x =>
      Ends (StepIs R) r.1 x.1 ∧ ∃ b, session.goes_on r.1 = ok b ∧ PartyIs chan Is ⟨if b then some r.2 else none⟩ x.2 := by
  cases h with
  | some h =>
  obtain ⟨hc, hp, ha, hi⟩ := h
  have lens : ∀ s, I.channel s = ok (chan s, set s) := m.lens
  unfold session.advance
  simp only [lens, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (receive_spec w answers hc hp ha (m.first _ _ _ _ hi) y) fun ⟨r, c⟩ hr => ?_)
  simp only [Party.round]
  rcases e : st.ch.receive calls st.waiting (bytes y.val) with a | ⟨l, ch⟩ <;> simp only [e] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, err_bind]
    rw [unstuck, if_neg (by simp)]; exact Runs.ok ⟨rfl, _, rfl, .none⟩
  obtain ⟨L, hr, hL, hf, rfl, hF, hc'⟩ := hr
  obtain rfl : r = _ := hr
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (m.step _ _ _ L l (hf ▸ (m.keep _ _ _ _ c hi).1) ((m.get ..).symm ▸ hc') hL hF) fun ⟨r, s'⟩ hr => ?_)
  simp only [ok_bind]
  rcases e' : T.step (st.ch.absorb calls l) st.state l with a | ⟨n, ch', st'⟩ <;> simp only [e'] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    rw [unstuck, if_neg (by simp)]; exact Runs.ok ⟨rfl, _, rfl, .none⟩
  obtain ⟨N, hr, hc, hq, hl⟩ := hr
  obtain rfl : r = _ := hr
  have hp' : ch'.party := hq ▸ hp
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  cases N <;> cases n <;> simp only [Left] at hl <;> simp only [lens, bind_tc_ok, Std.uncurry_apply_pair]
  · rw [unstuck, if_neg (by split_ifs <;> simp)]
    refine spec_bind (send_spec w answers hc hp' hl.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    have live : PartyIs chan Is ⟨some (set s' c')⟩ (some ⟨ch'.sent, st', _⟩) :=
      .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2).2⟩
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3
    · exact (spec_ok _).2 ⟨trivial, _, rfl, live⟩
    · exact (spec_ok _).2 ⟨h3, _, rfl, live⟩
  · rw [unstuck, if_neg (by split_ifs <;> simp)]
    refine spec_bind (send_spec w answers hc hp' hl.2.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨⟨hl.1, h3⟩, _, rfl, .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2.2).2⟩⟩
  · rw [unstuck, if_neg (by simp)]
    exact spec_bind (message_spec w answers hc hp' hl.1) fun v hv => (spec_ok _).2 ⟨hv, _, rfl, .none⟩
  · rw [if_pos hp'] at hl
    rw [spec_ok] at hl
    replace hl : Results I T R stuck s' st' := hl
    unfold Results at hl
    by_cases c : ∃ a, T.atParty st' = .ok a ∧ stuck a
    · obtain ⟨a, e, h⟩ := id c
      rw [if_pos c] at hl
      rw [unstuck, if_pos ⟨a, by rw [e]; rfl, h⟩, show I.party_result s' = .div from hl]
      exact bind_tc_div _
    rw [if_neg c] at hl
    rw [unstuck, if_neg fun ⟨a, e, h⟩ => c ⟨a, by cases e' : T.atParty st' <;> rw [e'] at e <;> cases e; rfl, h⟩]
    refine spec_bind hl fun ⟨r, s''⟩ hr => ?_
    cases r <;> cases e : T.atParty st' <;> simp only [e, Wire.Ends] at hr <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
theorem round_runs (p st) (y : Slice U8) (h : PartyIs chan Is p st) :
    Runs (session.Party.round I p ctx y) (unstuck stuck (Party.round calls T st (bytes y.val))) fun r x =>
      Ends (StepIs R) r.1 x.1 ∧ PartyIs chan Is r.2 x.2 := by
  obtain ⟨p⟩ := p
  unfold session.Party.round session.Party.served
  cases h with
  | none =>
    simp only [asks, Wire.check_eq, if_true, bind_tc_ok, Std.uncurry_apply_pair, Party.round]
    rw [unstuck, if_neg (by simp)]; exact Runs.ok ⟨rfl, .none⟩
  | some h =>
    simp only [show I.served _ ctx = _ from m.served _ _ _ _ h.2.2.2 h.1 h.2.1, asks, Wire.check_eq, if_true, bind_tc_ok, Std.uncurry_apply_pair]
    refine runs_then (advance_runs w m (.some h) y) fun ⟨r, s⟩ _ _ ⟨h1, b, h2, h3⟩ => ?_
    simp only [Std.uncurry_apply_pair, h2, bind_tc_ok]
    cases b <;> exact (spec_ok _).2 ⟨h1, h3⟩
/-- The coordinator's calls do not read the party's result. -/
theorem coordinator_same : CoordinatorMeets chan Is I calls T ctx RB := fun c st h => m.coordinator w answers c st h
end Refine.GlazeEngine
