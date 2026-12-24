import MoulinHelped.Adaptive.Proof.WrapOnline
import MoulinHelped.Adaptive.Proof.WrapOnTurn
/-! # The moves of sessions of four rounds -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s : State G} {l : Pads G} {a γ : OnlineRun G} {c : ℕ} {h : Held G} {w' : World G} {t : τ} {opened : List (Party G × Task G × ℕ)}
  {r : Broadcast G} {ts : List ℕ} {msg : Bytes} {pool : ReadyBatch}

theorem static_reply (n r v) (w' : World G) (h : Held G) (t : τ) :
    lawWith (α := Response G) (K.static g C) (call (Move.online (.fastNext n r v)) : Calls G _) (w', h, t) =
      (@State.answer (Bad.of C) G _ _ (K.hooks g C) (.fastNext n r v) h.s t).map fun y => ((y.1.1 : Response G), w', { h with s := y.1.2 }, y.2) :=
  (static_online ..).trans (PMF.map_comp ..)
theorem static_brief (n ts msg v) (w' : World G) (h : Held G) (t : τ) :
    lawWith (α := Response G) (K.static g C) (call (Move.online (.fastSign n ts msg v)) : Calls G _) (w', h, t) =
      (@State.answer (Bad.of C) G _ _ (K.hooks g C) (.fastSign n ts msg v) h.s t).map fun y => ((y.1.1 : Response G), w', { h with s := y.1.2 }, y.2) :=
  (static_online ..).trans (PMF.map_comp ..)
theorem veil_on : veilO C (a.on r) = (veilO C a).on r := by unfold veilO OnlineRun.on; split_ifs <;> rfl
theorem veil_onward : veilS C (s.onward c a r) = (veilS C s).onward c (veilO C a) r := by
  simp only [veilS, State.onward, List.map_set, veil_on]
theorem Far.onward_out (far : Far K C s l opened h) (hc : s.runs[c]? = some a) (ha : a.party ∉ C) :
    Far K C (s.onward c a r) l opened { h with s := h.s.onward (num C s c) a r } := by
  have side := far.fast.onward hc r
  rw [if_neg ha] at side
  have hb : (a.on r).party ∉ C := ha
  exact ⟨by simp only [State.onward]; rw [filter_set_yes hc (by simpa using ha) (by simpa using hb), far.runs]; rfl, far.tags, far.stored, far.sessions,
    far.spent, by simp only [State.onward]; rw [filter_set_no hc (by simpa using ha) (by simpa using hb)]; exact far.ghosts, side⟩
theorem Far.onward_in (far : Far K C s l opened h) (hc : s.runs[c]? = some a) (ha : a.party ∈ C) (idle : a.wait = none ∧ a.result = none) :
    Far K C (s.onward c a r) l opened h := by
  have side := far.fast.onward hc r
  rw [if_pos ha] at side
  have hb : (a.on r).party ∈ C := ha
  refine ⟨by simp only [State.onward]; rw [filter_set_no hc (by simpa using ha) (by simpa using hb), far.runs], far.tags, far.stored, far.sessions,
    far.spent, ?_, side⟩
  simp only [State.onward]
  rw [filter_set_yes hc (by simpa using ha) (by simpa using hb)]
  exact forall₂_left far.ghosts _ fun _ => ⟨fun _ => idle.2, fun e => by simp [OnlineRun.on, idle.1, idle.2] at e⟩
theorem follows_onward (S : Set K g C) (c r x) : Follows K g C (.move (.online (.fastNext c r x))) := by
  rintro z b ⟨w', h, t⟩ good
  obtain rfl : t = z.2 := good.same.1
  rw [flagged, lazy_online]
  show Pair _ (PMF.map _ (K.onward g C true c r x z)) (lawWith _ (_ <$> onwardB g C b.z c r x) _)
  have quiet : Pair (Fits K C (x := .move (.online (.fastNext c r x)))) (PMF.pure (.quiet, z, false || decide (z.1.Spoils z.1)))
      (PMF.pure (some (.quiet, { b with z := veil C z.1 }), w', h, z.2)) :=
    Pair.pure (.inr ⟨_, rfl, spoils_same rfl, good.mind ▸ good⟩)
  have ev : (veil C z.1).s.runs[c]? = (z.1.s.runs[c]?).map (veilO C) := List.getElem?_map
  have ew : (veil C z.1).s.fast.waits = z.1.s.fast.waits := rfl
  rw [lawWith_map, good.mind, Kit.onward, onwardB, ev, ew]
  rcases hc : z.1.s.runs[c]? with _ | a
  · exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ quiet
  rcases hk : z.1.s.fast.waits.lookup c with _ | k
  · exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ quiet
  obtain ⟨a', ha', idle⟩ := good.far.fast.idle (c, k) (by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 hk; rw [e]; simp)
  obtain rfl : a = a' := Option.some.inj (hc.symm.trans ha')
  simp only [Option.map_some, Option.elim_some, lawWith_map, PMF.map_comp]
  have homes : Homes (tasks z.1.w) (z.1.s.onward c a r) := good.homes.put (b := a.on r) (good.homes a (List.mem_of_getElem? hc))
  have key : Pair (Turns K C (tasks z.1.w) z.1.opened w' h) (K.turn g C true z.1.fallen c (a.on r) x (k r 0) (z.1.s.onward c a r) z.1.links z.2)
      (lawWith (K.static g C) (turnB g C z.1.fallen (veilS C (z.1.s.onward c a r)) (veilL C z.1.links) c (veilO C (a.on r)) x (k r 0) fun v =>
        if a.party ∈ C then pure .quiet else call (Move.online (.fastNext (num C z.1.s c) r v))) (w', h, z.2)) := by
    by_cases ha : a.party ∈ C
    · exact turn_in (good.far.onward_in hc ha ⟨idle.1, idle.2.1⟩) homes good.same.2 (get_put hc _) ha idle ⟨rfl, rfl, rfl⟩
        fun v => ⟨.quiet, by rw [if_pos ha]; rfl⟩
    · refine turn_out S good.sane.2 (good.far.onward_out hc ha) homes good.same.2 (get_put hc _) ha idle ⟨rfl, rfl, rfl⟩ fun v => ?_
      rw [if_neg ha, static_reply, @answer_onward (Bad.of C), good.far.cut.at hc ha, good.far.fast.waits c a hc ha, hk,
        num_parties (s := z.1.s) (s₂ := z.1.s.onward c a r) (parties_set (b := a.on r) hc rfl)]
  rw [veil_onward, veil_on, ← (num_veil (C := C) (s := z.1.s)).1, ← veilO_who (C := C) (b := a)] at key
  refine key.map fun u y e => .inr ⟨{ b with z := { veil C z.1 with s := y.1.2.1, links := y.1.2.2 } }, ?_, spoils_same rfl, ?_⟩
  · exact congrArg (fun ρ => some (ρ, _)) (congrArg Prod.fst e.2.1)
  · have := good.online e.2
    rw [good.mind, ← e.1] at this
    exact this

theorem veil_short : veilO C (a.short ts msg) = (veilO C a).short ts msg := by unfold veilO OnlineRun.short; split_ifs <;> rfl
theorem veil_briefed : veilS C (briefed s c a pool ts msg) = briefed (veilS C s) c (veilO C a) pool ts msg := by
  have e₁ : veilO C (a.left pool ts) = (veilO C a).left pool ts := by unfold veilO OnlineRun.left; split_ifs <;> rfl
  simp only [briefed, veilS, State.put, State.add, List.map_set, List.map_append, List.map_cons, List.map_nil, e₁, veil_short]
theorem lift_zero {p : PostCommit G (Option ReadyBatch)} : lift g C a p 0 = id := by
  funext b
  unfold lift bumpRun
  rcases p.head g with _ | _ | _ | _ <;> try rfl
  dsimp only
  split <;> simp
/-- The shadow opens a session of six rounds, whose first step moves nothing. -/
theorem ghost_signs (S : Set K g C) {n : ℕ} (hγ : h.ghosts[n]? = some γ) (res : γ.result = some (some pool)) (ha : γ.party ∈ C)
    (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, pool.image n ≠ none) (cap : h.s.attemptsSpent ≤ G.maxAttempts) : ∃ ρ γ₂,
    lawWith (α := Response G) (K.static g C) (call (Move.online (.sign (2 * n + 1) ts msg)) : Calls G _) (w', h, t) =
      PMF.pure (ρ, w', { h with ghosts := h.ghosts.set n (γ.left pool ts) ++ [γ₂] }, t) := by
  let _ := Bad.of C
  let x : State G := { h.s with runs := h.s.runs ++ [γ] }
  let p : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> signing γ.transcript.task γ.party pool ts msg
  have law : lawOf K g p (γ.wave ts msg).transcript (γ.wave ts msg).own.1 t = PMF.pure (0, t) := S.fine.ahead_other ..
  refine ⟨.quiet, fin g (γ.wave ts msg) p (say g (γ.wave ts msg) p), ?_⟩
  rw [static_sign, reply_wave _ _ _ _ _ hγ, answer_wave]
  simp only [List.getElem?_concat_length, res]
  rw [if_pos ⟨ok.1, ok.2.1, ok.2.2, by simp only [State.spent, if_neg (not_spends ha _)]; exact cap⟩, shadow, onK_map,
    settle_kit t _ (waved_get x ..), law]
  simp only [PMF.pure_map, afterO, lift_zero, List.map_id, id, State.waved, x]
  simp [p]
theorem follows_brief (S : Set K g C) (c ts msg x) : Follows K g C (.move (.online (.fastSign c ts msg x))) := by
  rintro z b ⟨w', h, t⟩ good
  obtain rfl : t = z.2 := good.same.1
  rw [flagged, lazy_online]
  show Pair _ (PMF.map _ (K.brief g C true c ts msg x z)) (lawWith _ (_ <$> briefB g C b.z c ts msg x) _)
  have quiet : Pair (Fits K C (x := .move (.online (.fastSign c ts msg x)))) (PMF.pure (.quiet, z, false || decide (z.1.Spoils z.1)))
      (PMF.pure (some (.quiet, { b with z := veil C z.1 }), w', h, z.2)) :=
    Pair.pure (.inr ⟨_, rfl, spoils_same rfl, good.mind ▸ good⟩)
  have ev : (veil C z.1).s.runs[c]? = (z.1.s.runs[c]?).map (veilO C) := List.getElem?_map
  have far : Far K C z.1.s z.1.links z.1.opened h := good.far
  rw [lawWith_map, good.mind, Kit.brief, briefB, ev]
  rcases hc : z.1.s.runs[c]? with _ | a
  · exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ quiet
  obtain ⟨o, eo⟩ := veilO_form (C := C) (b := a)
  have er : (veilO C a).result = a.result := by rw [eo]
  have eb (pool) : Briefs (veilO C a) pool ts = Briefs a pool ts := by rw [eo]; rfl
  simp only [Option.map_some, Option.elim_some, er, eb, veilO_who, veilO_transcript]
  rcases hr : a.result.join with _ | pool
  · exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ quiet
  have res : a.result = some (some pool) := Option.join_eq_some_iff.1 hr
  simp only [Option.elim_some]
  by_cases ok : Briefs a pool ts
  swap
  · rw [if_neg ok, if_neg ok]; exact (PMF.pure_map ..).symm ▸ (PMF.pure_map ..).symm ▸ quiet
  rw [if_pos ok, if_pos ok, show (veil C z.1).opened = z.1.opened from rfl]
  by_cases cap : G.maxAttempts < spent C (z.1.opened ++ [(a.party, a.transcript.task, ts.length)])
  · rw [if_pos cap, PMF.map_comp]
    refine Pair.all fun l hl y hy => .inl ⟨.inr (.inr fun k => not_le.2 cap ?_), .inl ?_⟩
    · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
      exact k.2
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
  rw [if_neg cap]
  simp only [lawWith_map, PMF.map_comp]
  have hm := good.homes a (List.mem_of_getElem? hc)
  have homes : Homes (tasks z.1.w) (briefed z.1.s c a pool ts msg) := (good.homes.put (b := a.left pool ts) hm).add hm
  have get : (briefed z.1.s c a pool ts msg).runs[z.1.s.runs.length]? = some (a.short ts msg) := put_length (s := z.1.s) ▸ get_add ..
  have free := far.fast.free_wait hc (.inr (by rw [res]; nofun))
  have side : Sides K C (briefed z.1.s c a pool ts msg) z.1.links h.s.fast := (far.fast.put (b := a.left pool ts) hc rfl free).add
  have key : Pair (Turns K C (tasks z.1.w) (z.1.opened ++ [(a.party, a.transcript.task, ts.length)]) w' h)
      (K.turn g C true z.1.fallen z.1.s.runs.length (a.short ts msg) x (fastSigning a.transcript.task a.party pool ts msg)
        (briefed z.1.s c a pool ts msg) z.1.links z.2)
      (lawWith (K.static g C) (turnB g C z.1.fallen (veilS C (briefed z.1.s c a pool ts msg)) (veilL C z.1.links) z.1.s.runs.length (veilO C (a.short ts msg)) x
        (fastSigning a.transcript.task a.party pool ts msg) fun v => if a.party ∈ C then call (Move.online (.sign (2 * gnum C z.1.s c + 1) ts msg))
          else call (Move.online (.fastSign (num C z.1.s c) ts msg v))) (w', h, z.2)) := by
    rw [spent_add] at cap
    by_cases ha : a.party ∈ C
    · obtain ⟨γ, hγ, gh⟩ := far.ghost hc ha
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gh.same (.inr (by rw [hr]; rfl))
      have idle : ¬ a.wait.isSome := fun e => by rw [gh.once e] at res; cases res
      have cut := far.cut.put_in (b := a.left pool ts) hc ha ha
      obtain ⟨ρ, γ₂, e⟩ := ghost_signs (w' := w') (t := z.2) (msg := msg) S hγ (g5.trans res) (g1 ▸ ha) ⟨ok.1, ok.2.1, ok.2.2.1⟩ (far.spent.1 ▸ far.spent.2)
      refine turn_in (h₂ := { h with ghosts := h.ghosts.set (gnum C z.1.s c) (γ.left pool ts) ++ [γ₂] })
        ⟨by simpa [briefed, State.add, OnlineRun.short, ha] using cut.runs, cut.tags, cut.stored, cut.sessions,
          by rw [spent_add, if_neg (not_spends ha _)]; exact far.spent, ?_, side⟩ homes good.same.2 get ha ⟨rfl, rfl, ok.2.2.2⟩ ⟨rfl, rfl, rfl⟩
        fun v => ⟨ρ, by rw [if_pos ha]; exact e⟩
      have : (briefed z.1.s c a pool ts msg).runs.filter (·.party ∈ C) =
          (z.1.s.put c (a.left pool ts)).runs.filter (·.party ∈ C) ++ [a.short ts msg] := by simp [briefed, State.add, OnlineRun.short, ha]
      rw [this, filter_put (b := a.left pool ts) hc ha ha]
      exact List.rel_append (forall₂_set (a := a.left pool ts) (x := γ.left pool ts) far.ghosts _ ⟨fun e => (idle e).elim, fun _ => ⟨g1, g2, g3, g4, rfl, g6⟩⟩)
        (.cons (a := a.short ts msg) ⟨fun _ => rfl, fun e => by simp [OnlineRun.short] at e⟩ .nil)
    · have put := far.put_out (b := a.left pool ts) hc ha rfl free
      have nums := num_add (C := C) (s := z.1.s.put c (a.left pool ts)) (a := a.short ts msg)
      rw [put_length] at nums
      refine turn_out (h₂ := { h with s := @State.briefed (Bad.of C) G h.s (num C z.1.s c) a pool ts msg }) S good.sane.2
        ⟨by simpa [briefed, State.add, State.briefed, State.put, OnlineRun.short, ha] using put.runs, far.tags, far.stored, far.sessions,
          by rw [spent_add]; exact ⟨by simp only [State.briefed, State.spent, far.spent.1], not_lt.1 cap⟩,
          by simpa [briefed, State.add, OnlineRun.short, ha] using put.ghosts, side⟩ homes good.same.2 get ha ⟨rfl, rfl, ok.2.2.2⟩ ⟨rfl, rfl, rfl⟩ fun v => ?_
      rw [if_neg ha, static_brief, @answer_brief (Bad.of C), far.cut.at hc ha]
      simp only [res]
      rw [if_pos ⟨⟨ok.1, ok.2.1, ok.2.2.1, by simp only [State.spent, far.spent.1]; exact not_lt.1 cap⟩, ok.2.2.2⟩, briefed, nums.1, ← put.runs, put_length]
  rw [veil_briefed, veil_short, ← (num_veil (C := C) (s := z.1.s)).1, ← (num_veil (C := C) (s := z.1.s)).2, ← veil_length (C := C) (s := z.1.s)] at key
  rw [← veil_length (C := C) (s := z.1.s)]
  refine key.map fun u y e => .inr ⟨{ b with z := { veil C z.1 with
    s := y.1.2.1, opened := z.1.opened ++ [(a.party, a.transcript.task, ts.length)], links := y.1.2.2 } }, ?_, spoils_same rfl, ?_⟩
  · exact congrArg (fun ρ => some (ρ, _)) (congrArg Prod.fst e.2.1)
  · have := good.online e.2
    rw [good.mind, ← e.1] at this
    exact this
end MoulinHelped.Adaptive.Wrap
