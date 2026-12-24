import Refine.ChainRelay.Proof.TickPark
import Refine.ChainRelay.Proof.TickLate
import Refine.ChainRelay.Proof.Holder
import Refine.ChainRelay.Proof.Turn
/-! The loops of a tick in the code. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

/-- The lists keep their lengths, and at most k actions are added. -/
structure Grows (s t : Spec.State) (k : ℕ) : Prop where
  wants : t.wants.length = s.wants.length
  waiting : t.waiting = s.waiting
  votes : t.peers.map (·.votes.length) = s.peers.map (·.votes.length)
  actions : t.actions.length ≤ s.actions.length + k
theorem Grows.refl (s : Spec.State) : Grows s s 0 := ⟨rfl, rfl, rfl, le_rfl⟩
theorem Grows.trans {s t u a b c} (g : Grows s t a) (h : Grows t u b) (e : a + b ≤ c) : Grows s u c :=
  ⟨h.wants.trans g.wants, h.waiting.trans g.waiting, h.votes.trans g.votes, by have := g.actions; have := h.actions; omega⟩
theorem grows_markLate (C : Spec.Conf) (s : Spec.State) (t : ℕ) : Grows s (Spec.markLate C s t) 0 := by
  refine ⟨by simp [Spec.markLate], rfl, ?_, le_rfl⟩
  apply List.ext_getElem (by simp [Spec.markLate])
  intro i _ _
  simp only [Spec.markLate, List.getElem_map, List.getElem_mapIdx]
  split <;> rfl
theorem replay_actions (s : Spec.State) :
    (Spec.replay s).actions.length ≤ s.actions.length + (s.peers.map (·.votes.length)).sum := by
  simp only [Spec.replay, List.length_append, List.length_flatMap, Nat.add_le_add_iff_left]
  conv_rhs => rw [← List.zipIdx_map_fst 0 s.peers, List.map_map]
  refine List.sum_le_sum fun x _ => ?_
  dsimp only [Function.comp]
  split
  · simp
  · simpa using List.length_filter_le ..

variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem park_due_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) : core.Relay.park_due LI HI r now ⦃ x =>
    nats x.1.val = (Spec.parkDue C s now.nanos).1 ∧ Rep LI HI C x.2 (Spec.parkDue C s now.nanos).2 ∧
    Grows s (Spec.parkDue C s now.nanos).2 0 ∧ x.1.val.length ≤ s.wants.length ∧
    ∀ w ∈ x.1.val, w.val < s.wants.length ⦄ := by
  unfold core.Relay.park_due core.Relay.park_due_loop Spec.parkDue
  step with due_spec now h as ⟨due, hd⟩
  obtain ⟨d1, d2⟩ := due_facts s now.nanos
  rw [← hd] at d1 d2 ⊢
  have := due.property
  refine index_loop _ (fun k (x : core.Relay L H × alloc.vec.Vec Usize) => ∃ t,
    ((nats due.val).take k).foldl (fun (parked, t) w => (if (Spec.park C t now.nanos w).1 then parked ++ [w] else parked,
      (Spec.park C t now.nanos w).2)) ([], s) = (nats x.2.val, t) ∧ Rep LI HI C x.1 t ∧ Spec.Ok C t ∧ Grows s t 0 ∧
    x.2.val.length ≤ k ∧ ∀ w ∈ x.2.val, w.val < s.wants.length) _ _ _ _ (by simp)
    ⟨s, rfl, h, fine, .refl s, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r1, parked⟩ hj e ⟨t, h1, h2, h3, h4, h5, h6⟩
    have hj : j.val < due.val.length := by simpa using hj
    dsimp only at h1 h2 h5 h6
    rw [take_fold _ _ _ (by simpa [nats] using hj), h1]
    have hw := d2 due.val[j.val].val (List.mem_map_of_mem (List.getElem_mem hj))
    simp only [core.Relay.park_due_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj, nats, List.getElem_map]
    generalize due.val[j.val] = w at hw ⊢
    step with park_spec now h2 h3 w (h4.wants ▸ hw) as ⟨b, r2, hb, hr⟩
    obtain ⟨p1, p2, p3, p4⟩ := park_facts C t now.nanos w.val
    have g := h4.trans ⟨p1, p2, p3, p4 ▸ le_rfl⟩ (b := 0) le_rfl
    rw [← hb]
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, _, rfl, rfl, hr, h3.park _, g, by dsimp only; omega, h6⟩
    · simp only [if_true]
      step as ⟨p, hp⟩
      refine ⟨_, rfl, _, by simp [hp], rfl, hr, h3.park _, g, by simp [hp, h5], fun v hv => ?_⟩
      rw [hp] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact h6 v hv
      · rw [List.mem_singleton.1 hv]; exact hw
  · rintro it it' ⟨r1, parked⟩ e ⟨t, h1, h2, -, h4, h5, h6⟩
    simp only [core.Relay.park_due_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [nats])] at h1
    rw [h1]
    exact ⟨_, rfl, rfl, h2, h4, h5.trans (by simpa [nats] using d1), h6⟩

variable [Ext]
theorem tick_loop0_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 61) (hv : Few s)
    (due : alloc.vec.Vec Usize) (hl : due.val.length ≤ 2 ^ 33) (hd : ∀ w ∈ due.val, w.val < s.wants.length) :
    core.Relay.tick_loop0 LI HI ⟨0#usize, due.len⟩ r now due ⦃ x => ∃ t,
      (nats due.val).foldl (Spec.pursue C · now.nanos) s = t ∧ Rep LI HI C x t ∧ Spec.Ok C t ∧ Grows s t (2 ^ 51) ∧
      Spec.Rising t ⦄ := by
  unfold core.Relay.tick_loop0
  refine index_loop _ (fun k (x : core.Relay L H) => ∃ t, ((nats due.val).take k).foldl (Spec.pursue C · now.nanos) s = t ∧
    Rep LI HI C x t ∧ Spec.Ok C t ∧ Grows s t (k * 2 ^ 18) ∧ Spec.Rising t) _ _ _ _ (by simp)
    ⟨s, rfl, h, fine, (Grows.refl s).trans (.refl s) (Nat.zero_le _), up⟩ ?_ ?_
  · rintro j it it' r1 hj e ⟨t, h1, h2, h3, h4, h5⟩
    have hj : j.val < due.val.length := by simpa using hj
    rw [take_fold _ _ _ (by simpa [nats] using hj), h1]
    have hw := hd _ (List.getElem_mem hj)
    simp only [core.Relay.tick_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj, nats, List.getElem_map]
    generalize due.val[j.val] = w at hw ⊢
    have := h4.actions
    step with pursue_spec now h2 h3 h5 (by omega) (few_of h4.votes hv) w (h4.wants ▸ hw) as ⟨r2, hr⟩
    obtain ⟨p1, p2, p3, p4⟩ := pursue_frame h.fixed.fits h3 now.nanos w.val
    exact ⟨_, rfl, hr, h3.pursue h.fixed.fits _, h4.trans ⟨p1, p2, p3, p4⟩ (by omega), h5.pursue h.fixed.fits h3 _ _⟩
  · rintro it it' r1 e ⟨t, h1, h2, h3, h4, h5⟩
    simp only [core.Relay.tick_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [nats])] at h1
    exact ⟨_, rfl, t, h1, h2, h3, h4.trans (.refl t) (by simp; omega), h5⟩

theorem tick_loop1_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (up : Spec.Rising s)
    (ha : s.actions.length < 2 ^ 61) (hv : Few s)
    (due : alloc.vec.Vec Usize) (hl : due.val.length ≤ 2 ^ 33) (hd : ∀ w ∈ due.val, w.val < s.wants.length) :
    core.Relay.tick_loop1 LI HI ⟨0#usize, due.len⟩ r now due ⦃ x => ∃ t,
      (nats due.val).foldl (fun t w => if Spec.better C t now.nanos w = none then Spec.pursue C t now.nanos w else t) s = t ∧
      Rep LI HI C x t ∧ Spec.Ok C t ∧ Grows s t (2 ^ 51) ⦄ := by
  unfold core.Relay.tick_loop1
  refine index_loop _ (fun k (x : core.Relay L H) => ∃ t, ((nats due.val).take k).foldl
    (fun t w => if Spec.better C t now.nanos w = none then Spec.pursue C t now.nanos w else t) s = t ∧
    Rep LI HI C x t ∧ Spec.Ok C t ∧ Grows s t (k * 2 ^ 18) ∧ Spec.Rising t) _ _ _ _ (by simp)
    ⟨s, rfl, h, fine, (Grows.refl s).trans (.refl s) (Nat.zero_le _), up⟩ ?_ ?_
  · rintro j it it' r1 hj e ⟨t, h1, h2, h3, h4, h5⟩
    have hj : j.val < due.val.length := by simpa using hj
    rw [take_fold _ _ _ (by simpa [nats] using hj), h1]
    have hw := hd _ (List.getElem_mem hj)
    simp only [core.Relay.tick_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj, nats, List.getElem_map]
    generalize due.val[j.val] = w at hw ⊢
    have := h4.actions
    step with better_spec now h2 w (h4.wants ▸ hw) as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none =>
      simp only [Option.isNone_none, Option.map_none, if_true]
      step with pursue_spec now h2 h3 h5 (by omega) (few_of h4.votes hv) w (h4.wants ▸ hw) as ⟨r2, hr⟩
      obtain ⟨p1, p2, p3, p4⟩ := pursue_frame h.fixed.fits h3 now.nanos w.val
      exact ⟨_, rfl, hr, h3.pursue h.fixed.fits _, h4.trans ⟨p1, p2, p3, p4⟩ (by omega), h5.pursue h.fixed.fits h3 _ _⟩
    | some v =>
      simp only [Option.map_some, reduceCtorEq, if_false]
      exact (spec_ok _).2 ⟨_, rfl, h2, h3, h4.trans (.refl t) (by omega), h5⟩
  · rintro it it' r1 e ⟨t, h1, h2, h3, h4, -⟩
    simp only [core.Relay.tick_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [nats])] at h1
    exact ⟨_, rfl, t, h1, h2, h3, h4.trans (.refl t) (by simp; omega)⟩

theorem tick_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) (up : Spec.Rising s) (ha : s.actions.length < 2 ^ 60)
    (hs : s.wants.length ≤ 2 ^ 33) (hw : s.waiting.length ≤ 2 ^ 48) (hv : (s.peers.map (·.votes.length)).sum ≤ 2 ^ 48) :
    core.Relay.tick LI HI r now ⦃ x => Rep LI HI C x (Spec.tick C s now.nanos) ⦄ := by
  have few : Few s := fun y hy =>
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)).trans_lt (hv.trans_lt (by norm_num))
  unfold core.Relay.tick Spec.tick Spec.search
  step with due_spec now h as ⟨d0, hd0⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  have first : (if d0.val.isEmpty then Result.ok r else core.Relay.mark_late LI HI r now) ⦃ x => ∃ t,
      (if Spec.due s now.nanos = [] then s else Spec.markLate C s now.nanos) = t ∧ Rep LI HI C x t ∧ Spec.Ok C t ∧
      Grows s t 0 ⦄ := by
    rw [← hd0]
    by_cases c : d0.val = []
    · simpa [c, nats] using ⟨h, fine, .refl s⟩
    · rw [if_neg (by simp [c]), if_neg (by simp [c, nats])]
      exact spec_mono (mark_late_spec now h fine) fun x hx => ⟨_, rfl, hx, fine.markLate, grows_markLate ..⟩
  obtain ⟨r1, e1, s1, es1, h1, ok1, g1⟩ := spec_imp_exists first
  have u1 : Spec.Rising s1 := by rw [← es1]; split; exacts [up, up.markLate _]
  rw [e1, es1, bind_tc_ok]
  obtain ⟨⟨parked, r2⟩, e2, p1, h2, g2, p2, p3⟩ := spec_imp_exists (park_due_spec now h1 ok1)
  have ok2 := ok1.parkDue (now := now.nanos)
  have u2 := u1.parkDue (C := C) now.nanos
  replace g2 := g1.trans g2 (c := 0) le_rfl
  generalize Spec.parkDue C s1 now.nanos = z at *
  obtain ⟨ps, s2⟩ := z
  dsimp only at p1 h2 g2 p2 p3 ok2 u2 ⊢
  subst p1
  simp only [e2, bind_tc_ok, uncurry_apply_pair]
  step with due_spec now h2 as ⟨d2, hd2⟩
  obtain ⟨q1, q2⟩ := due_facts s2 now.nanos
  rw [← hd2] at q1 q2 ⊢
  have a2 := g2.actions
  have w2 := g2.wants
  obtain ⟨r3, e3, s3, es3, h3, ok3, g3, u3⟩ := spec_imp_exists (tick_loop0_spec now h2 ok2 u2 (by omega) (few_of g2.votes few) d2
    (by simp [nats] at q1; omega) fun w hw => q2 _ (List.mem_map_of_mem hw))
  rw [e3, es3, bind_tc_ok]
  replace g3 := g2.trans g3 le_rfl
  have a3 := g3.actions
  have w1 := g1.wants
  obtain ⟨r4, e4, s4, es4, h4, ok4, g4⟩ := spec_imp_exists (tick_loop1_spec now h3 ok3 u3 (by omega) (few_of g3.votes few) parked
    (by omega) fun w hw => by rw [g3.wants, ← w1]; exact p3 w hw)
  rw [e4, es4, bind_tc_ok]
  replace g4 := g3.trans g4 le_rfl
  have a4 := g4.actions
  have turn : (match r4.turn with
      | none => ok r4
      | some t => do
        let b ← core.cmp.PartialOrd.le.trait_default core.time.Duration.Insts.CoreCmpPartialOrdDuration t now
        if b then core.Relay.take_turn LI HI r4 now else ok r4 : Result (core.Relay L H)) ⦃ x => ∃ t,
      (if s4.turn.any (· ≤ now.nanos) then Spec.takeTurn C s4 now.nanos else s4) = t ∧ Rep LI HI C x t ∧ Spec.Ok C t ∧
      Grows s4 t 2 ⦄ := by
    have same : Grows s4 s4 2 := (Grows.refl s4).trans (.refl s4) (by omega)
    rw [show s4.turn = r4.turn.map (·.nanos) by rw [← h4.state]; rfl]
    cases r4.turn with
    | none => exact (spec_ok _).2 ⟨s4, rfl, h4, ok4, same⟩
    | some t =>
      simp only [time_le, bind_tc_ok, Option.map_some, Option.any_some]
      split
      · obtain ⟨a, b, c, d⟩ := @takeTurn_frame C s4 now.nanos
        exact spec_mono (take_turn_spec now h4 ok4 (by omega) (few_of g4.votes few)) fun x hx =>
          ⟨_, rfl, hx, ok4.takeTurn, a, b, c, d⟩
      · exact (spec_ok _).2 ⟨s4, rfl, h4, ok4, same⟩
  refine spec_bind turn ?_
  rintro r4 ⟨s5, es5, h4, ok4, g5⟩
  rw [es5]
  replace g4 := g4.trans g5 le_rfl
  clear es5 g5 turn es4 e4
  generalize s5 = s4 at h4 ok4 g4 ⊢
  have a4 := g4.actions
  have fin : ∀ r5 s5, Rep LI HI C r5 s5 → Spec.Ok C s5 → s5.actions.length + s5.waiting.length < 2 ^ 63 →
      (do let r6 ← core.Relay.expire LI HI r5 now; core.Relay.serve LI HI r6 now) ⦃ x =>
        Rep LI HI C x (Spec.serve C (Spec.expire C s5 now.nanos) now.nanos) ⦄ := by
    intro r5 s5 h5 ok5 a5
    step with expire_spec now h5 as ⟨r6, h6⟩
    exact serve_spec now h6 ok5.expire a5
  have wt := g4.waiting
  have plain := fin r4 s4 h4 ok4 (by rw [wt]; omega)
  rw [show s4.replay = r4.replay.map (·.nanos) by rw [← h4.state]; rfl]
  cases r4.replay with
  | none => simpa only [bind_tc_ok, Option.map_none, Option.any_none, Bool.false_eq_true, if_false] using plain
  | some t =>
    simp only [time_le, bind_tc_ok, Option.map_some, Option.any_some]
    split
    · have := replay_actions s4
      rw [g4.votes] at this
      step with replay_spec h4 ok4 (by rw [g4.votes]; omega) as ⟨r5, h5⟩
      exact fin _ _ h5 ok4.replay (by rw [show (Spec.replay s4).waiting = s.waiting from wt]; omega)
    · simpa only [bind_tc_ok] using plain

end Refine.ChainRelay.Round
