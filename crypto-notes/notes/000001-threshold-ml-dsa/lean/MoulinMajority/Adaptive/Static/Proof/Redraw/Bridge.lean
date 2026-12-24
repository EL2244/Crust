-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.Bridge`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.BridgeCrew
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
namespace Later
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {w : World G} {a b : PrepRun G} {c k n : ℕ} {κ : PrepResult G} {h : Party G}
  {ω ω' : Draw G} {r : Broadcast G} {p : Private G} {I : SessionId G} {X : Scene G}

def madeBefore (l : List (SessionId G)) (I : SessionId G) : ℕ := (l.take (l.idxOf I)).countP (·.1 matches .keygen _)
theorem put_shut (two : 2 ≤ a.transcript.past.length) :
    (shut w c a r p κ).put k ω = shut (w.put k ω) c (w.putRun k ω a) r p κ := by
  have e : ((shut w c a r p κ).put k ω).runs = (shut (w.put k ω) c (w.putRun k ω a) r p κ).runs := by
    rw [put_runs, shut, shut, List.map_set, put_runs, ← putRun_closed two]; rfl
  exact congrArg (World.mk · w.tags (w.put k ω).tables w.committed) e
theorem first_run {z : World G} (e : Shows ρ z b X ω) (i : z.index b.transcript = some k) (s : U.σ) : (firstOf ρ U n z b X.κ).run s =
    if X.Sound ω then (if k < n then X.anew ω else pure 0).map (·, s) else pure (0, U.lose s) := by
  have t : (∃ m ∈ z.index b.transcript, m < n) ↔ k < n := by simp [i]
  simp only [firstOf, mode', e.sound, t, e.added, e.redraw, true_and]
  by_cases hs : X.Sound ω
  · rw [if_neg (not_not.2 hs), if_pos hs]
    split_ifs
    · exact Eq.refl _
    · exact (PMF.pure_map (·, s) 0).symm
  · rw [if_pos hs, if_neg hs]; exact Eq.refl _
variable (keeps : Keeps) (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (ha : w.runs[c]? = some a) (i : w.index a.transcript = some k)
  (hI : a.transcript.sid = some I) (new : w.committed.lookup I = none) (hears : w.hears c r p = some (.inr (.done κ)))
  (two : 2 ≤ a.transcript.past.length)
include keeps hG hρ ha i hI new hears two
theorem shut_sane (hw : w.Sane ρ) (v : Party G → OutputShares) : ((shut w c a r p κ).add I v).Sane ρ :=
  (keeps G ρ hG hρ).2.1 _ _ _ hw (pass_moves ha (by simp [i]) two hI new hears v)
theorem shut_explains (e : w.Explains ρ k ω) (v : Party G → OutputShares) : ((shut w c a r p κ).add I v).Explains ρ k ω := by
  show (((shut w c a r p κ).put k ω).add I v).Sane ρ
  rw [put_shut two]
  exact shut_sane (w := w.put k ω) (c := c) (a := w.putRun k ω a) (k := k) keeps hG hρ (by rw [post_put_get, ha]; rfl)
    (by simpa using i) (by simpa using hI) new
    ((hears_put _ rfl rfl).trans hears) (by simpa using two) e v
theorem shut_settled (hw : w.Sane ρ) : Settled a := by
  obtain ⟨c', -, f⟩ := fine_of_mem (shut_sane keeps hG hρ ha i hI new hears two hw 0).toTidy (closed_mem (r := r) (p := p) (κ := κ) ha)
  have long : a.transcript.task.slots ≠ 0 → 18 ≤ a.transcript.past.length + 1 := (kept_long hG f rfl).2.2
  unfold Settled
  split
  · exact two
  · have := long ‹_›; omega
include passed
theorem same_explains (hw : w.Sane ρ) (lead : a.transcript.task.IsLeader h) (e : w.Explains ρ k ω)
    (same : (scene ρ ((shut w c a r p κ).add I 0) (closed a r p κ) κ h).Same ω ω') : w.Explains ρ k ω' := by
  refine ⟨tidy_put k ω' hG hw.toTidy, fun b' hb' y hy => ?_⟩
  rw [put_runs] at hb'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  rw [putRun_log] at hy
  rw [e.seen _ (put_runs w k ω ▸ List.mem_map_of_mem hb) y (by rwa [putRun_log])]
  by_cases ib : w.index b.transcript = some k
  swap
  · rw [put_own w k ω hw.tables b ib, put_own w k ω' hw.tables b ib]
  have hp := past_of_rid (rid_of_index i)
  have sane := shut_sane keeps hG hρ ha i hI new hears two hw 0
  obtain ⟨b₁, mem, log, rid, own⟩ : ∃ b₁ ∈ (shut w c a r p κ).runs, b₁.log = b.log ∧ b₁.transcript.sid = b.transcript.sid ∧
      ∀ ω, ((shut w c a r p κ).put k ω).own (w.putRun k ω b₁) = (w.put k ω).own (w.putRun k ω b) := by
    obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
    by_cases t : c = c'
    · subst t
      cases ha.symm.trans hc'
      refine ⟨_, closed_mem ha, rfl, closed_rid hp, fun ω => ?_⟩
      rw [put_shut two, putRun_closed two]
      exact own_closed (shut_settled keeps hG hρ ha i hI new hears two hw).put
    · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne t).trans hc'), rfl, rfl, fun _ => rfl⟩
  obtain ⟨hj, m⟩ := mate_under passed hG hρ sane (closed_mem ha) rfl mem (rid ▸ rid_of_index ib)
    (rid.trans ((rid_eq_of_index ib i).trans (closed_rid hp).symm))
  have holds (ω) : (w.put k ω).own (w.putRun k ω b) =
      (scene ρ ((shut w c a r p κ).add I 0) (closed a r p κ) κ h).holds ω b₁.party := by
    rw [← scene_holds passed hG hρ sane (closed_mem ha) rfl lead (k := k) ((index_rid (closed_rid hp)).trans i),
      holds_put_mate m.mate]
    exact (own ω).symm
  rw [holds, holds]
  have sent : y.1 ∈ b₁.log.reverse.map (·.1) := List.mem_map_of_mem (List.mem_reverse.2 (log ▸ hy))
  rw [m.sent sane.toTidy] at sent
  exact same _ hj _ (List.mem_of_mem_take sent)
theorem step_pass (hw : w.Sane ρ) (lead : a.transcript.task.IsLeader h) (s : U.σ) :
    let X := scene ρ ((shut w c a r p κ).add I 0) (closed a r p κ) κ h
    let l := w.committed.map (·.1) ++ [I]
    step ρ ((withFirst ρ (firstOf ρ U n)).given k ω) (.reply c r p) (w.put k ω, s) =
      (if X.Sound ω then (if k < n then X.anew ω else pure 0).map (·, s) else pure (0, U.lose s)).bind fun y =>
        (U.enter ⟨a.party, X.d.afterCommit, l.idxOf I, madeBefore l I, κ.revealed, X.takes ω y.1 a.party⟩ y.2).map
          fun z => (z.1, ((shut w c a r p κ).put k ω).add I y.1, z.2) := by
  intro X l
  have hp := past_of_rid (rid_of_index i)
  have sane := shut_sane keeps hG hρ ha i hI new hears two hw 0
  have i₁ : (shut w c a r p κ).index (closed a r p κ).transcript = some k := (index_rid (closed_rid hp)).trans i
  have e := scene_shows (ω := ω) passed hG hρ sane (closed_mem ha) rfl lead i₁
  have shows : Shows ρ ((shut w c a r p κ).put k ω) (w.putRun k ω (closed a r p κ)) X ω := ⟨e.1, e.2, e.3, e.4, e.5, e.6⟩
  obtain ⟨c', -, f⟩ := fine_of_mem sane.toTidy (closed_mem (r := r) (p := p) (κ := κ) ha)
  have own : ((shut w c a r p κ).put k ω).own (w.putRun k ω (closed a r p κ)) = X.holds ω a.party := by
    rw [← scene_holds passed hG hρ sane (closed_mem ha) rfl lead i₁]
    exact (holds_put_mate (f.mate (List.cons_ne_nil _ _)).1).symm
  have entry (v) : (((shut w c a r p κ).put k ω).add I v).entryAt I (w.putRun k ω (closed a r p κ)) κ =
      ⟨a.party, X.d.afterCommit, l.idxOf I, madeBefore l I, κ.revealed, X.takes ω v a.party⟩ := by
    have keys : (((shut w c a r p κ).put k ω).add I v).committed.map (·.1) = l := List.map_append
    have look : (((shut w c a r p κ).put k ω).add I v).committed.lookup I = some v := by
      show (w.committed ++ [(I, v)]).lookup I = some v
      rw [List.lookup_append, new]; simp
    have own' : (((shut w c a r p κ).put k ω).add I v).own (w.putRun k ω (closed a r p κ)) = X.holds ω a.party := own
    simp only [World.entryAt, keys, look, own', putRun_seat, putRun_dg]
    congr 1
    rw [madeBefore, ← keys, ← List.map_take, List.countP_map]; rfl
  simp only [step]
  rw [reply_pass _ (a := w.putRun k ω a) (by rw [post_put_get, ha]; rfl) (by simp [i]) (by simpa using two) (by simpa using hI)
    ((hears_put _ rfl rfl).trans hears), ← put_shut two, ← putRun_closed two, World.firstAt,
    if_neg (show ¬ (((shut w c a r p κ).put k ω).committed.lookup I).isSome from by
      rw [show ((shut w c a r p κ).put k ω).committed = w.committed from rfl, new]; simp), bind_map_left, StateT.run_bind,
    ← first_run shows (by simpa using i₁) s]
  refine (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun y => ?_))
  rw [StateT.run_map, ← entry y.1, PMF.monad_map_eq_map, PMF.map_comp]
  rfl
end Later
open MoulinMajority.Adaptive.Later in
theorem bridges (keeps : Keeps) (passed : AllCommitted) : Bridges := by
  intro G ρ w k c r p hG hρ pass ⟨ω₀, hw⟩
  have pass' : AtPass k (.reply c r p) (w.put k ω₀) := by
    obtain ⟨c', r', p', a, κ, e, ha, i, new, take⟩ := pass
    refine ⟨c', r', p', w.putRun k ω₀ a, κ, e, by rw [post_put_get, ha]; rfl, by simpa using i, by simpa using new, ?_⟩
    simp only [put_tags, putRun_dg, put_apart, apart_putRun]
    rw [putRun_eq]; exact take
  obtain ⟨a, κ, I, ha, i, hI, new, hears, two⟩ := atPass_spec hw.toTidy pass'
  have hp := past_of_rid (rid_of_index i)
  have f := hw.runs c a ha
  obtain ⟨h, lead⟩ := leads_exists hG f.task.1
  have sane := shut_sane keeps hG hρ ha i hI new hears two hw 0
  have i₁ : (shut (w.put k ω₀) c a r p κ).index (closed a r p κ).transcript = some k := (index_rid (closed_rid hp)).trans i
  have ends := scene_passes (h := h) passed hG hρ sane (closed_mem ha) rfl lead
  refine ⟨shut (w.put k ω₀) c a r p κ, closed a r p κ, I, scene ρ ((shut (w.put k ω₀) c a r p κ).add I 0) (closed a r p κ) κ h,
    (w.committed.map (·.1) ++ [I]).idxOf I, madeBefore (w.committed.map (·.1) ++ [I]) I, closed_mem ha, i₁, rfl, rfl,
    (closed_rid (p := p) (κ := κ) hp).trans hI, new, ends.1,
    ends.2, fun ω ω' e same => ?_, fun ω e => ⟨fun v => ?_, ?_, fun U s n => ?_⟩⟩
  · exact (put_explains ρ w k ω₀ ω').1
      (same_explains keeps passed hG hρ ha i hI new hears two hw lead ((put_explains ρ w k ω₀ ω).2 e) same)
  · exact shut_explains keeps hG hρ ha i hI new hears two ((put_explains ρ w k ω₀ ω).2 e) v
  · have := scene_holds (ω := ω) passed hG hρ sane (closed_mem ha) rfl lead i₁
    exact this
  · rw [← put_put w k ω₀ ω]
    exact step_pass keeps passed hG hρ ha i hI new hears two hw lead s
end MoulinMajority.Adaptive
