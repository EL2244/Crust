import MoulinHelped.Adaptive.Proof.CheckHostB
/-! # The moves of the game with falls, written out -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem tame_of (h : z.Sane) : Tame z := by
  let _ := Bad.of z.fallen
  intro c a ha
  have f := h.tidy.runs c a ha
  refine ⟨f.task, fun J hJ => ?_, fun h0 => ?_⟩
  · have hne : a.transcript.past ≠ [] := Transcript.rid_isSome.1 (by rw [show a.transcript.sid = some J from hJ]; rfl)
    refine ⟨?_, Stop.lookup_isSome_of_index hJ (f.mate hne).2⟩
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 (show a.transcript.past.getLast?.map _ = some J from hJ)
    show (if _ then _ else _) = _
    rw [if_pos f.task.2, (f.nonce r hr).1]
  · obtain ⟨k₀, hk₀⟩ := member_first (Task.plan a.transcript.task) a.transcript.task a.party
    have hg : a.transcript.gots = [] := by simp [Transcript.gots, h0]
    have hs := f.sent
    rw [hg, steps, hk₀, PartySteps.sent_fly_nil, List.map_eq_singleton_iff] at hs
    obtain ⟨y, hy, e⟩ := hs
    have hl : a.log = [y] := by simpa using congrArg List.reverse hy
    have hb := h.seen a (List.mem_of_getElem? ha) y (by rw [hl]; exact List.mem_singleton_self _)
    refine ⟨?_, f.early.2.1 (by simp [h0]), f.early.2.2.1 (by simp [h0]), ?_⟩
    · rw [hl]; obtain ⟨y1, y2⟩ := y; cases e; cases hb; rfl
    · rcases e' : a.result with _ | κ
      · rfl
      · have := (f.kept κ).1 e'
        rw [hg, PartySteps.after_nil, steps, hk₀] at this; cases this
theorem tame_bump (h : Tame z) : Tame (bump z I D) := fun c a ha =>
  ⟨(h c a ha).1, fun J hJ => ⟨((h c a ha).2.1 J hJ).1, lookup_bump ((h c a ha).2.1 J hJ).2⟩, (h c a ha).2.2⟩
theorem tame_add (h : Tame z) : Tame (add z I T) := fun c a ha => letI := Bad.of z.fallen
  ⟨(h c a ha).1, fun J hJ => ⟨((h c a ha).2.1 J hJ).1, Stop.lookup_isSome_append (m := [(I, T)]) ((h c a ha).2.1 J hJ).2⟩, (h c a ha).2.2⟩
theorem add_bump (h : z.w.tables.lookup I = none) : add z I (T + D) = bump (add z I T) I D := by
  let _ := Bad.of z.fallen
  have htab : z.w.tables.map (fun y => if y.1 = I then (y.1, y.2 + D) else y) = z.w.tables :=
    (List.map_congr_left fun y hy => if_neg fun e => Stop.lookup_ne_none' (List.mem_map.2 ⟨y, hy, e⟩) h).trans (List.map_id _)
  simp only [add, bump, World.bump, List.map_cons, htab, if_true]
/-- A session that is not live stays so. -/
theorem host_live : ∀ y ∈ (Host g x z).support, Live S y.2 → Live S z := by
  intro y hy ⟨h1, h2⟩
  cases x with
  | fall j =>
    rw [host_fall_eq, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    split_ifs at h1 h2
    · rw [Stand.fallen_without] at h1
      exact ⟨h1.mono_left (subset_insert _ _), h2⟩
    · exact ⟨h1, h2⟩
  | move x =>
    let _ := Bad.of z.fallen
    obtain ⟨e, st⟩ := host_steps x y hy
    refine ⟨by rwa [Stand.fallen, e] at h1, ?_⟩
    obtain ⟨m, hm⟩ := step_committed st
    rw [← hm, List.lookup_append, Option.or_eq_none_iff] at h2
    exact h2.1
/-- A reply that does not pass. -/
theorem host_on (h : Takes z I c r p a k) (hT : (z.w.tables.lookup I).isSome) (nd : ∀ κ, k ≠ .done κ) :
    Host g (.move (.reply c r p)) z = (dith a).map (went z c r p a k) := by
  let _ := Bad.of z.fallen
  rw [host_reply_eq, answer_reply _ _ _ h.1 h.2.2]
  simp only [World.drawn, h.2.1, if_pos hT, pure_bind, settle_go nd, dith]
  split_ifs with hd
  · show (fixed g ((_ <$> sample _) >>= fun y => pure _)).map _ = _
    rw [bind_map_left, Up.fixed_bind]
    simp only [fixed_pure']
    rw [show fixed g (sample _ : Box.X _) = _ from PMF.bind_pure _, PMF.map_bind, PMF.monad_map_eq_map, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1; funext u
    exact PMF.pure_map _ _
  · rw [pure_bind]
    exact (PMF.pure_map _ _).trans (PMF.pure_map (went z c r p a k) a.own.2).symm
/-- A reply that passes ends the life of the session. -/
theorem host_done {κ} (h : Takes z S.I c r p a (.done κ)) : ∀ y ∈ (Host g (.move (.reply c r p)) z).support, ¬ Live S y.2 := by
  let _ := Bad.of z.fallen
  intro y hy ⟨_, h2⟩
  obtain ⟨μ, e⟩ := (host_reply_moves y hy).2
  rw [answer_reply_id μ h.1 h.2.2] at e
  have e2 := congrArg (fun u : Response G × World G => u.2.committed) e
  rcases (settle_form μ (W := z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (c := c)
    (b := heard a r (z.names c p) (if Draws a then μ.dither (z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2))
    (.done κ)).2.2.2 with ⟨e3, h3⟩ | ⟨κ', J, u, -, hJ, hn, e3⟩
  · have := h3 κ S.I rfl h.2.1
    rw [← e3, e2, h2] at this; cases this
  · obtain rfl : S.I = J := Option.some.inj (h.2.1.symm.trans hJ)
    rw [← e2, e3, List.lookup_append, hn] at h2
    simp at h2
/-- The move that draws a table. -/
theorem host_new : ∀ y ∈ (Host g x z).support, y.2.w.tables = z.w.tables ∨ ∃ c r p a k I T, x = .move (.reply c r p) ∧ Takes z I c r p a k ∧
    z.w.tables.lookup I = none ∧ y.2.w.tables = (I, T) :: z.w.tables := by
  let _ := Bad.of z.fallen
  intro y hy
  match x, y, hy with
  | .fall j, y, hy =>
    rw [host_fall_eq, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; left; split_ifs <;> rfl
  | .move (.start j t), y, hy =>
    rw [host_start_eq, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; left; split_ifs <;> rfl
  | .move .look, y, hy =>
    rw [host_look_eq, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact .inl rfl
  | .move (.abort c), y, hy =>
    rcases ha : z.w.runs[c]? with _ | a
    · rw [host_abort_none ha, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact .inl rfl
    · rw [host_abort_eq ha, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact .inl rfl
  | .move (.online u), y, hy => exact .inl (by rw [(host_online u y hy).2])
  | .move (.reply c r p), y, hy =>
    rcases Stop.moves_tables (host_reply_moves y hy).2 with e | ⟨c', r', p', a, k, I, T, e, ha, hh, hI, hl, ht⟩
    · exact .inl e
    · cases e
      exact .inr ⟨c, r, p, a, k, I, T, rfl, ⟨ha, hI, hh⟩, hl, ht⟩
theorem host_tables : ∀ y ∈ (Host g x z).support, z.w.tables <:+ y.2.w.tables := by
  intro y hy
  rcases host_new y hy with e | ⟨_, _, _, _, _, _, _, -, -, -, e⟩ <;> rw [e]
  exact List.suffix_cons _ _
theorem host_draw (h : Takes z I c r p a k) (hT : z.w.tables.lookup I = none) :
    Host g (.move (.reply c r p)) z = (unif (Table G)).bind fun T => Host g (.move (.reply c r p)) (add z I T) := by
  let _ := Bad.of z.fallen
  rw [host_reply_eq, answer_draw real_still h.1 h.2.1 h.2.2 hT]
  show (fixed g ((_ <$> sample _) >>= fun y => _)).map _ = _
  rw [bind_map_left, Up.fixed_bind, show fixed g (sample _ : Box.X _) = _ from PMF.bind_pure _, PMF.map_bind]
  congr 1; funext T
  exact (host_reply_eq (z := add z I T)).symm
/-- The fall of a party of the crew ends the life of the session. -/
theorem host_fall {j} (hj : j ∈ S.crew) (may : z.May j) : ∀ y ∈ (Host g (.fall j) z).support, ¬ Live S y.2 := by
  intro y hy ⟨h1, _⟩
  rw [host_fall_eq, if_pos may, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  rw [Stand.fallen_without] at h1
  exact disjoint_left.1 h1 (mem_insert_self _ _) hj
/-- All other moves read no stream inside the crew. -/
theorem host_off (hT : (z.w.tables.lookup S.I).isSome) (hD : S.Inner D) (off : ¬ On S z x) (tells : ¬ Tells S z x)
    (fall : ∀ j ∈ S.crew, x = .fall j → ¬ z.May j) :
    Host g x (bump z S.I D) = (Host g x z).map fun y => (y.1, bump y.2 S.I D) := by
  let _ := Bad.of z.fallen
  have far {b : PrepRun G} (h : b.party ∉ S.crew) : Apart S.I D b := .inr fun j => ⟨hD _ _ (.inl h), hD _ _ (.inr h)⟩
  match x, off, tells, fall with
  | .fall j, _, _, fall =>
    rw [host_fall_eq, host_fall_eq, PMF.pure_map]
    by_cases may : z.May j
    swap
    · rw [if_neg may, if_neg (show ¬ (bump z S.I D).May j from may)]
    have hj : j ∉ S.crew := fun h => fall j h rfl may
    rw [if_pos may, if_pos (show (bump z S.I D).May j from may), history_bump fun i => ⟨hD _ _ (.inl hj), hD _ _ (.inr hj)⟩,
      without_bump fun i => ⟨hD _ _ (.inl hj), hD _ _ (.inr hj)⟩]
  | .move (.start j t), _, _, _ =>
    rw [host_start_eq, host_start_eq, PMF.pure_map]
    show PMF.pure (if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome = true then _ else _) = _
    split_ifs <;> rfl
  | .move .look, _, _, _ => rw [host_look_eq, host_look_eq, PMF.pure_map]; rfl
  | .move (.online u), _, _, _ =>
    rw [bump, host_online_eq]
    refine map_congr' fun y hy => ?_
    rw [bump, (host_online u y hy).2]
  | .move (.abort c), _, tells, _ =>
    rcases ha : z.w.runs[c]? with _ | a
    · rw [host_abort_none ha, host_abort_none (z := bump z S.I D) ha, PMF.pure_map]
    rw [host_abort_eq ha, host_abort_eq (z := bump z S.I D) ha, PMF.pure_map]
    split_ifs with h
    · have : Apart S.I D a := by
        by_cases hc : a.party ∈ S.crew
        · exact .inl fun e => tells ⟨c, a, rfl, ha, hc, e, h⟩
        · exact far hc
      rw [show owned (bump z S.I D) a = owned z a from own_bump this]; rfl
    · rfl
  | .move (.reply c r p), off, _, _ =>
    rw [host_reply_eq, host_reply_eq, PMF.map_comp]
    show (fixed g ((answer Task.plan (real G) (.reply c r (z.names c p)) (z.w.bump S.I D)).run z.s)).map _ = _
    rw [answer_bump real_still hT fun a k ha hh => ?_, StateT.run_map, Up.fixed_map, PMF.map_comp]
    · rfl
    by_cases hc : a.party ∈ S.crew
    · exact .inl fun e => off ⟨c, r, p, a, k, rfl, hc, ha, e, hh⟩
    · exact far (b := took a r) hc
end MoulinHelped.Adaptive.Chk
