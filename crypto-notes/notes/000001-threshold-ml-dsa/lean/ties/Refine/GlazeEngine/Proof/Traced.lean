import Refine.GlazeEngine.Proof.Whole
/-! # A run of the code under any coordinator -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake keyOf)
open Relay

/-- A reply that is taken has the form of the round. -/
theorem landed_of {σ A B : Type} {O} {S : Session σ A B} {p : Party σ} {y z} (h : (Party.round O S (some p) y).1 = .ok z) :
    ∃ l, land p.waiting.fields p.ch.parties p.ch.place y = some l := by
  rcases e : land p.waiting.fields p.ch.parties p.ch.place y with _ | l
  · simp only [Party.round, Chan.receive, e] at h
    cases h
  · exact ⟨l, rfl⟩
theorem fed [glaze_engine.Ext] {E σ : Type} {I : engine.Engine E} {c Is} {S : Session σ (Option Glaze.Coins × Given) Bytes} {coins}
    (step : ∀ p st (y : Slice U8) r, PartyIs (·.channel) Is p st → session.Party.round (code I) p c y = ok r →
      Ends (StepIs Made) r.1 (Party.round calls S st (bytes y.val)).1 ∧ PartyIs (·.channel) Is r.2 (Party.round calls S st (bytes y.val)).2) :
    ∀ (ys : List (Slice U8)) p st, PartyIs (·.channel) Is p st → feed I c p ys = ok (.Ok (.Done coins)) → ∃ s ∈ st, ∃ tr last, ∃ y : Slice U8, ∃ l x,
      Through calls S s tr last ∧ ys.getLast? = some y ∧ (Party.round calls S (some last) (bytes y.val)).1 = .ok (.done x) ∧ Made coins x ∧
      List.Forall₂ (fun (y : Slice U8) t => land t.1.waiting.fields t.1.ch.parties t.1.ch.place (bytes y.val) = some t.2) ys (tr ++ [(last, l)])
  | [], _, _, _, e => by cases ok_injective e
  | y :: ys, p, st, h, e => by
    rw [feed] at e
    obtain ⟨⟨a, p'⟩, er, e⟩ := ran e
    obtain ⟨h1, h2⟩ := step p st y _ h er
    have took {u} (ea : a = .Ok u) : ∃ s ∈ st, ∃ z l, (Party.round calls S (some s) (bytes y.val)).1 = .ok z ∧ StepIs Made u z ∧
        land s.waiting.fields s.ch.parties s.ch.place (bytes y.val) = some l := by
      subst ea
      obtain ⟨z, ez, hz⟩ := ended_of h1
      rcases st with _ | s
      · cases ez
      · exact (landed_of ez).elim fun l hl => ⟨s, rfl, z, l, ez, hz, hl⟩
    split_ifs at e with stop
    · obtain ⟨s, rfl, z, l, ez, hz, hl⟩ := took (ok_injective e)
      obtain rfl : ys = [] := stop.resolve_right (by rw [show a = _ from ok_injective e]; nofun)
      cases z <;> try exact hz.elim
      exact ⟨s, rfl, [], s, y, l, _, .done s, rfl, ez, hz, .cons hl .nil⟩
    · rcases a with u | _
      swap; · exact (stop (.inr rfl)).elim
      obtain ⟨s, rfl, z, l, -, -, hl⟩ := took rfl
      obtain ⟨s', es, tr, last, y', l', x, th, gl, rest⟩ := fed step ys p' _ h2 e
      refine ⟨s, rfl, (s, l) :: tr, last, y', l', x, .reply es hl th, ?_, rest.1, rest.2.1, .cons hl rest.2.2⟩
      rw [List.getLast?_cons, gl]; rfl

theorem traced [glaze_engine.Ext] : Traced := fun w c q K task seed G D j z ys coins => by
  intro a σ S far string sits ez e
  have asked := ((requests w).2 q).2
  split_ifs at asked with pl
  swap; · cases ok_injective (ez.symm.trans ((asked.2.2 _ _).2 ..))
  obtain ⟨p, ep, -⟩ := asked
  obtain ⟨B, hB, go⟩ := boxed w q p ep far G D j _ sits
  obtain ⟨Is, h1, h2, -⟩ := pools w _ _ _ lattice _ _ q p B _ ep go rfl rfl
  have start := h2 c K task seed fun _ => rfl
  rw [ez, spec_ok] at start
  obtain ⟨⟨s, y₀⟩, es, hs, hy⟩ := ended_of start
  obtain ⟨fit, es⟩ := start_ready es
  have runs := h1 c
  dsimp only at runs
  rw [unguarded _ fit] at runs
  obtain ⟨s', same, tr, last, y, l, x, rest⟩ := fed (S := S) (fun p st y r h er => by
    have := runs.1 (hB c string) p st y h
    dsimp only at this
    split_ifs at this
    · simp [Glaze.Runs, er] at this
    · simpa only [Glaze.Runs, er, spec_ok] using this) ys _ _ hs e
  obtain rfl : s = s' := Option.some.inj same
  clear start hs same
  refine ⟨_, tr, last, y, l, x, by rw [hy]; exact es, ?_, rest⟩
  clear rest
  obtain ⟨_, -, begun⟩ := bound (Truly.checked es).2
  obtain ⟨_, -, begun⟩ := bound begun
  cases begun
  exact ⟨pl.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl⟩
theorem echoed [glaze_engine.Ext] {E σ : Type} {I : engine.Engine E} {c Is} {S : Session σ (Option Glaze.Coins × Given) Bytes}
    (step : ∀ p st (y : Slice U8) r, PartyIs (·.channel) Is p st → session.Party.round (code I) p c y = ok r →
      Ends (StepIs Made) r.1 (Party.round calls S st (bytes y.val)).1 ∧ PartyIs (·.channel) Is r.2 (Party.round calls S st (bytes y.val)).2) :
    ∀ (ys : List (Slice U8)) p st rs, PartyIs (·.channel) Is p st → steps I c p ys = ok rs → List.Forall₂ (Ends (StepIs Made)) rs (told S st ys)
  | [], _, _, _, _, e => by cases ok_injective e; exact .nil
  | y :: ys, p, st, rs, h, e => by
    rw [steps] at e
    obtain ⟨r, er, e⟩ := ran e
    obtain ⟨t, et, e⟩ := ran e
    cases ok_injective e
    exact .cons (step p st y r h er).1 (echoed step ys _ _ t (step p st y r h er).2 et)
theorem spoke [glaze_engine.Ext] : Says := fun w c q K task seed G D j z ys rs => by
  intro a σ S far string sits ez e
  have asked := ((requests w).2 q).2
  split_ifs at asked with pl
  swap; · cases ok_injective (ez.symm.trans ((asked.2.2 _ _).2 ..))
  obtain ⟨p, ep, -⟩ := asked
  obtain ⟨B, hB, go⟩ := boxed w q p ep far G D j _ sits
  obtain ⟨Is, h1, h2, -⟩ := pools w _ _ _ lattice _ _ q p B _ ep go rfl rfl
  have start := h2 c K task seed fun _ => rfl
  rw [ez, spec_ok] at start
  obtain ⟨⟨s, y₀⟩, es, hs, hy⟩ := ended_of start
  obtain ⟨fit, es⟩ := start_ready es
  have runs := h1 c
  dsimp only at runs
  rw [unguarded _ fit] at runs
  exact ⟨s, by rw [hy]; exact es, echoed (S := S) (fun p st y r h er => by
    have := runs.1 (hB c string) p st y h
    dsimp only at this
    split_ifs at this
    · simp [Glaze.Runs, er] at this
    · simpa only [Glaze.Runs, er, spec_ok] using this) ys _ _ rs hs e⟩
end Refine.GlazeEngine
