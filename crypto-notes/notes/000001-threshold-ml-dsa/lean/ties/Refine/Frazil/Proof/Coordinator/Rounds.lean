import Refine.Frazil.Proof.Coordinator.Rests
/-! # A round -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
variable [X : Ext]

/-- What follows the reading of the answers. -/
def after (c : Coordinator) (r : coordinator.Run) (S : U32) (μ : Digest) : core.result.Result coordinator.Read Abort →
    Result (core.result.Result coordinator.Turn Abort × Coordinator)
  | .Ok (.Reply reply) => Coordinator.step c r S μ reply.deref
  | .Ok (.Passed passed) => Coordinator.passed c r passed
  | .Ok (.Due keys) => do let (t, c) ← coordinator.levers.Coordinator.ask_rests c r S keys; ok (.Ok t, c)
  | .Ok (.Rest s) => coordinator.levers.Coordinator.responded c r s
  | .Err e => do let c ← Coordinator.close c r; ok (.Err e, c)

theorem cut_round {aes} (hX : Real X aes) {c b r f} (h : At c b) (hn : Small b) (hb : b.run = none) (S : U32) (μ : Digest)
    (ht : b.task = some (S.val, bytes μ.val)) (hr : IsLive r f) (he : Ends c.group.profile r f)
    (hf : if f.due = [] then FitLive c.group.profile f else FitDue c.group.profile f) (cut : f.Cuts) (hi : f.index → Pulls c.group.profile 4)
    (m : Messages) (x) (hx : b.roundCut c.group S.val (bytes μ.val) f (owned m.val) = some x) :
    Coordinator.read c r S μ m ⦃ o c' r' => after c' r' S μ o ⦃ Gave next c x ⦄ ⦄ := by
  have W := hX.words
  have hS := h.fit.task _ ht
  have k := fit_cases hf
  have room : Room (2 ^ 33) b := (small_room hn).mono (by norm_num)
  have shut (e : Abort) : after c r S μ (.Err e) ⦃ Gave next c (.error e, b.close c.group f) ⦄ := by
    unfold after
    step with close_spec W h room (by norm_num) he (fun z => ⟨hr.fields.2.2.2.2.2.2.2.2, k.2.2.1 z⟩) as ⟨c2, m3⟩
    exact ⟨rfl, m3⟩
  unfold Coordinator.read
  unfold Board.roundCut at hx
  step with cut_bytes_spec W h.fixed.1.row hr he hf cut as ⟨i, hi'⟩
  step with sized_spec m c.group.profile.t i as ⟨s, hs⟩
  rw [hi'] at hs
  split
  swap
  · rw [if_pos (mt hs.2 ‹_›)] at hx
    obtain rfl := Option.some.inj hx
    exact (spec_ok _).2 (shut _)
  have sz := hs.1 ‹_›
  rw [if_neg (not_not.2 sz)] at hx
  simp only [cuts_eq hr, cut, bind_tc_ok, decide_true, if_true]
  split at hx
  · rename_i plain
    obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.1 hx
    refine spec_mono (read_heads_spec W h hn S ⟨hS.1, hS.2⟩ μ hr he (k.2.1 plain) cut ⟨plain, hi⟩ m sz z hz) ?_
    rintro ⟨o, c1, r1⟩ ⟨m1, n1, e1, k1⟩
    show after c1 r1 S μ o ⦃ _ ⦄
    have eg : c1.group = c.group := m1.2.1
    have keeps : z.2.task = some (S.val, bytes μ.val) := by rw [n1.eq]; exact ht
    rcases z with ⟨_ | ⟨y | keys, f1⟩, b1⟩ <;> rcases o with (v | _ | a | _) | a <;> simp only [Matches, IsHead, false_and] at k1 <;> unfold after
    · obtain rfl := Option.some.inj hx
      step with close_spec W m1.1 n1.room (by norm_num) e1 (fun k => absurd plain k) as ⟨c2, m3⟩
      exact ⟨k1, m1.trans (eg ▸ m3)⟩
    · exact spec_mono (step_on hX m1.1 n1.room S μ keeps k1.2.1 (eg ▸ e1.form) (eg ▸ k1.2.2) v y (by rw [eg]; exact k1.1) x (eg ▸ hx))
        fun _ k => Gave.after m1 k
    · obtain rfl := Option.some.inj hx
      obtain ⟨⟨rfl, due⟩, live, mid⟩ := k1
      step with ask_rests_spec W m1.1 n1.room S keeps live (eg ▸ e1.form) (eg ▸ mid.plain.2) a (eg ▸ due) as ⟨t, c2, g⟩
      exact Gave.after m1 (eg ▸ g)
  · rename_i full
    have due := k.2.2.1 full
    unfold coordinator.levers.Coordinator.read_cut
    step as ⟨e, he'⟩
    rw [if_neg (by rw [he', List.isEmpty_iff]; exact fun z => full (by rw [← he.due, z]; rfl))]
    step with open_rests_spec W h S ⟨hS.1, hS.2⟩ μ hr he due m (by simpa only [Live.cutBytes, if_neg full] using sz) as ⟨o, ho⟩
    obtain rfl := Option.some.inj hx
    rcases ey : b.readsRests c.group S.val (bytes μ.val) f (owned m.val) with e | y <;> rw [ey] at ho <;> rcases o with a | a <;>
      simp only [Matches] at ho
    · exact ho ▸ shut _
    · obtain ⟨s, rfl, rfl⟩ := ho
      have := responded_spec W h room hb hr he (by have := due.order; split at this <;> omega) s
      cases s <;> exact this

theorem round_spec {aes} (hX : Real X aes) {c b} (h : At c b) (hn : Small b) (m : Messages) (x) (hx : b.round c.group (owned m.val) = some x) :
    Coordinator.round c m ⦃ Gave next c x ⦄ := by
  have W := hX.words
  have m0 := h.idle
  have fm := h.form.2
  have ht := h.plain.2.2.2.2.2.2
  have hrun := h.run
  unfold Coordinator.round
  unfold Board.round at hx
  simp only [core.option.Option.take]
  rcases et : c.task with _ | ⟨S, μ⟩ <;> rw [et] at ht <;> simp only [Option.map] at ht
  · have : b.run = none := Option.eq_none_iff_forall_ne_some.2 fun f hf => by simpa [ht] using (h.fit.run f hf).1
    rw [ht] at hx
    obtain rfl := Option.some.inj hx
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rw [← et]; rwa [show ({ b with run := none } : Board) = b by rw [← this]] at m0
  rcases er : b.run with _ | f <;> rw [er] at hrun <;> rw [ht, er] at hx
  · obtain rfl := Option.some.inj hx
    generalize c.run = o at hrun ⊢
    cases hrun
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rw [← et]; rwa [show ({ b with run := none } : Board) = b by rw [← er]] at m0
  generalize c.run = o at hrun fm ⊢
  cases hrun
  rename_i r hr
  have hS := h.fit.task _ ht
  have hf := fit_cases (h.fit.run f er).2
  have he := hr.ends hf.1 (fm r rfl)
  rw [et] at m0
  dsimp only at hx
  rw [← ht] at hx
  split at hx
  · step with cut_round hX m0.1 hn rfl S μ ht hr he (h.fit.run f er).2 ‹_› (h.fit.index.2 f er) m x hx as ⟨o, c1, r1, k⟩
    rcases o with (_ | _ | _ | _) | _ <;> exact spec_mono k fun _ k => Gave.after m0 k
  have plain := hf.2.2.2 ‹_›
  obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.1 hx
  step with read_spec W m0.1 hn S ⟨hS.1, hS.2⟩ μ hr he (hf.2.1 plain) ‹_› ⟨plain, h.fit.index.2 f er⟩ m z hz as ⟨o, c1, r1, m1, n1, e1, k1⟩
  have m2 := m0.trans m1
  have eg : c1.group = c.group := m2.2.1
  have keeps : z.2.task = some (S.val, bytes μ.val) ∧ z.2.run = none := by rw [n1.eq]; exact ⟨ht, rfl⟩
  rcases z with ⟨_ | ⟨y | ⟨keys, sig⟩, f1⟩, b1⟩ <;> rcases o with (v | a | _ | _) | a <;> simp only [Matches, IsRead, false_and] at k1
  · obtain rfl := Option.some.inj hx
    step with close_spec W m1.1 n1.room (by norm_num) e1 (fun k => absurd plain k) as ⟨c2, m3⟩
    exact ⟨k1, m2.trans (eg ▸ m3)⟩
  · exact spec_mono (step_on hX m1.1 n1.room S μ keeps.1 k1.2.1 (eg ▸ e1.form) (eg ▸ k1.2.2) v y (by rw [eg]; exact k1.1) x (eg ▸ hx)) fun _ k => Gave.after m2 k
  · refine spec_mono (passed_spec W m1.1 n1.room keeps.2 k1.2.1 (eg ▸ e1.form) (eg ▸ k1.2.2) a (keys, sig) (by rw [eg]; exact k1.1)) fun _ k => Gave.after m2 ?_
    rw [eg] at k
    cases sig <;> obtain rfl := Option.some.inj hx <;> exact k

theorem lists_holds : Lists := fun _ hX _ _ h hn => ⟨begin_spec hX.words h hn, resume_spec hX.words h (small_room hn) (by norm_num),
  abandon_spec hX.words h (small_room hn) (by norm_num), round_spec hX h hn⟩

end Refine.Frazil.Desk.Proof
