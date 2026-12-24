import MoulinHelped.Adaptive.Proof.SanePassed
/-! # A session that some party has passed -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β : Type} {F D C : Finset (Party G)} {j : Party G}

/-- Soundness reads the points of parties that count as honest alone. -/
theorem Packed.Sound.congr [Bad] {d : Transcript G} {x x' : Bool → Party G → Vals}
    (e : ∀ b, ∀ j ∈ Packed.dealtTo d.task b, j ∉ G.corrupt → x b j = x' b j) : Packed.Sound d x ↔ Packed.Sound d x' := by
  have core (b : Bool) (n : ℕ) : through G.point (Packed.core d.task b) (x b) n = through G.point (Packed.core d.task b) (x' b) n :=
    sum_congr rfl fun j hj => by
      have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
      rw [e b j this.1 (by simpa using this.2)]
  have values : Packed.values d.task x = Packed.values d.task x' := by
    funext b n; simp only [Packed.values, core]
  unfold Packed.Sound
  rw [values]
  exact and_congr_left' (forall_congr' fun b => exists_congr fun c => forall₂_congr fun j hj => forall_congr' fun hc => by rw [e b j hj hc])

/-! ## A session that some party has passed -/
section
variable [Bad] {ρ : Task G → Plan} {w : World G} {a b : PrepRun G} {κ : PrepResult G} {h : Party G} {k : ℕ} {ω : Draw G}
variable (hG : G.Ok) (hw : w.TidyF ρ) (ha : a ∈ w.runs) (kept : a.result = some κ)
include hG hw ha kept
/-- Once a party has passed, also one that has fallen since, each party that has not fallen is locked on the same transcript. -/
theorem World.TidyF.locked (hj : j ∈ a.transcript.task.honest) : ∃ b, Later.Mate ρ w a κ j b := Fallen.mate_of_passed hG hw ha kept hj
theorem World.TidyF.keeper : a.party ∈ a.transcript.task.holders ∪ a.transcript.task.receivers := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw ha
  by_cases hk : a.transcript.task.slots = 0
  · rw [Task.holders_plain hk]; exact f.task.2
  · exact mem_union_left _ (Later.packed_done ⟨hG, f.task.1, hk⟩ ((f.kept κ).1 kept)).2.2.1
/-- Two passes of one session give one result, on transcripts that differ in the last reply alone. -/
theorem World.TidyF.same_pass (hb : b ∈ w.runs) {κ' : PrepResult G} (kept' : b.result = some κ') (e : b.transcript.sid = a.transcript.sid) :
    κ' = κ ∧ b.transcript.task = a.transcript.task ∧ b.transcript.past.tail = a.transcript.past.tail := by
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw ha
  obtain ⟨c', hc', f'⟩ := Fallen.fine_of_mem hw hb
  have long := Fallen.kept_long hG f kept
  have long' := Fallen.kept_long hG f' kept'
  have task : b.transcript.task = a.transcript.task :=
    Later.task_of_rid e (Later.rid_of_past (List.ne_nil_of_length_pos (by omega)))
  obtain ⟨i, hi⟩ := honest_nonempty hG f.task.1
  obtain ⟨m, M⟩ := hw.locked hG ha kept (Later.honest_old hi)
  obtain ⟨m', M'⟩ := hw.locked hG hb kept' (Later.honest_old (task ▸ hi))
  obtain rfl : m' = m := Option.some.inj (M'.mate.symm.trans ((congrFun (Later.mate_congr e) i).trans M.mate))
  have len : b.transcript.past.length = a.transcript.past.length := M'.log.symm.trans M.log
  have up : b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1) := by
    rw [← M.upto, ← len, M'.upto]
  refine ⟨?_, task, ?_⟩
  · by_cases hk : a.transcript.task.slots = 0
    · obtain ⟨x, -, -, s⟩ := Fallen.lock_at hw hc hk kept
      obtain ⟨x', -, -, s'⟩ := Fallen.lock_at hw hc' (task ▸ hk) kept'
      rw [len, up, task, s] at s'
      cases s'; rfl
    · obtain ⟨l, -, -, out⟩ := Later.packed_done ⟨hG, f.task.1, hk⟩ ((f.kept κ).1 kept)
      obtain ⟨-, -, -, out'⟩ := Later.packed_done ⟨hG, f'.task.1, task ▸ hk⟩ ((f'.kept κ').1 kept')
      have same (n : ℕ) (hn : n ≤ 17) : b.transcript.reply n = a.transcript.reply n := by
        rw [← b.transcript.reply_upto_le (n := a.transcript.past.length - 1) (by omega) (by omega), up,
          a.transcript.reply_upto_le (by omega) (by omega)]
      rw [out, out', task]
      exact Packed.ended_congr (same 3 (by omega)) (same 7 (by omega)) (same 11 (by omega))
  · have := congrArg Transcript.past up
    simp only [Transcript.upto, len] at this
    rwa [show a.transcript.past.length - (a.transcript.past.length - 1) = 1 by omega, List.drop_one, List.drop_one] at this
/-- No stream between two parties that have not fallen is named. -/
theorem World.TidyF.keyed : let s := a.transcript.task.parties ∪ a.transcript.task.receivers; (w.sessionView ρ a.transcript).Keyed s s := by
  have one (i) (hi : i ∈ a.transcript.task.honest) (j) (hj : j ∈ a.transcript.task.honest) (ne : i ≠ j) :
      ((w.sessionView ρ a.transcript).own i).1.named j = none := by
    obtain ⟨b, m⟩ := hw.locked hG ha kept hi
    obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
    obtain ⟨c', -, fb⟩ := Fallen.fine_of_mem hw mem
    simp only [World.sessionView, m.mate, Option.elim]
    by_contra named
    have hk := fb.early.2.2.2 j (mem_sdiff.1 hj).2 (seat ▸ (mem_sdiff.1 hi).2) named
    rw [m.task] at hk
    have hn : a.transcript.task.receivers = ∅ := by
      generalize a.transcript.task = t at hk
      cases t <;> first | rfl | cases hk
    refine Fallen.mate_near m hw hk (mem_sdiff.1 hi).2 (i := j) ?_ ne.symm (.inl named)
    simpa [Task.honest, hn] using hj
  exact fun i hi j hj ne => ⟨one i hi j hj ne, one j hj i hi ne.symm⟩
theorem World.TidyF.not_doomed : ¬ w.Doomed a.transcript := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw ha
  rintro ⟨i, hi, j, hj, b, e, t⟩
  have ne : i ≠ j := by
    rintro rfl
    exact disjoint_left.1 (disjoint_old_new f.task.1) (mem_sdiff.1 hi).1 (mem_sdiff.1 hj).1
  obtain ⟨k₁, k₂⟩ := hw.keyed hG ha kept i (Later.honest_old hi) j (Later.honest_new hj) ne
  obtain ⟨-, seat, -, rid⟩ := mate_spec e
  have e : w.peerRun a.transcript i = some b := e
  simp only [World.sessionView, e, Option.elim] at k₁
  rcases t with t | ⟨b', e', t⟩
  · exact t k₁
  · have e' : w.peerRun a.transcript j = some b' := (congrFun (Later.mate_congr rid) j).symm.trans e'
    simp only [World.sessionView, e', Option.elim] at k₂
    exact t (seat ▸ k₂)
theorem World.TidyF.scene (hρ : Fitting ρ) (lead : a.transcript.task.IsLeader h) : (Later.scene ρ w a κ h).Ended ∨ (Later.scene ρ w a κ h).Packed := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw ha
  have keyed : (Later.scene ρ w a κ h).crew.Keyed a.transcript.task.parties a.transcript.task.parties :=
    fun i hi j hj ne => hw.keyed hG ha kept i (Later.honest_old hi) j (Later.honest_old hj) ne
  by_cases hk : a.transcript.task.slots = 0
  · refine .inl ⟨f.task.1, hρ _ f.task.1 hk, lead, keyed, fun j hj => ?_⟩
    have done : ((ρ a.transcript.task).party a.transcript.task j).after a.transcript.gots = .done κ :=
      (member_done hk).2 ((member_done hk).1 ((f.kept κ).1 kept))
    refine ⟨done, le_antisymm (Later.sent_le_of_done done) ?_⟩
    obtain ⟨b, m⟩ := hw.locked hG ha kept hj
    have := congrArg List.length (Fallen.mate_sent m hw)
    rw [List.length_map, List.length_reverse, m.log, List.length_take] at this
    exact (Later.gots_length a.transcript).trans_le (this.trans_le (min_le_right _ _))
  · have ok : Packed.Ok a.transcript.task := ⟨hG, f.task.1, hk⟩
    obtain ⟨long, goes, -, out⟩ := Later.packed_done ok ((f.kept κ).1 kept)
    exact .inr ⟨ok, lead, keyed, goes, out,
      fun j => ((Packed.stages G a.transcript.task ok (ρ a.transcript.task) j a.transcript rfl).2.1 long goes).2⟩
theorem World.TidyF.scene_holds (i : w.index a.transcript = some k) (hj : j ∈ a.transcript.task.honest) :
    (w.put k ω).holds a.transcript j = (Later.scene ρ w a κ h).holds ω j := by
  obtain ⟨b, m⟩ := hw.locked hG ha kept hj
  obtain ⟨-, seat, -, rid⟩ := mate_spec m.mate
  have ib : w.index b.transcript = some k := by rwa [index_rid rid]
  have drew : w.Drew k b ↔ j ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 := by
    simp only [World.Drew, ib, m.two, true_and, m.task, seat]
  rw [Later.holds_put_mate m.mate, Later.own_put hw.tables ib, Scene.holds,
    if_pos (show j ∈ (Later.scene ρ w a κ h).d.task.honest from hj)]
  simp only [Scene.crew, SessionView.holds, Later.scene_own m.mate, drew, seat]
  rfl
theorem World.TidyF.scene_sound (i : w.index a.transcript = some k) : (w.put k ω).Sound ρ a.transcript ↔ (Later.scene ρ w a κ h).Sound ω := by
  have holds {j} (hj : j ∈ a.transcript.task.parties) (hc : j ∉ G.corrupt) := hw.scene_holds (h := h) (ω := ω) hG ha kept i (Later.honest_old (mem_sdiff.2 ⟨hj, hc⟩))
  refine and_congr (forall₂_congr fun h0 hn => ?_) (forall_congr' fun hk => Packed.Sound.congr fun b j hj hc => ?_)
  · have old {b j} (hj : j ∈ a.transcript.task.dealtTo b) : j ∈ a.transcript.task.parties := by
      have := List.mem_toFinset.2 hj
      rw [seats_toFinset, if_pos hn] at this
      cases b
      · exact dealers_subset _ this
      · exact this
    have points (b j) (hj : j ∈ a.transcript.task.dealtTo b) (hc : j ∉ G.corrupt) :
        (w.put k ω).points ρ a.transcript b j = (Later.scene ρ w a κ h).points ω b j := by
      rw [World.points, Scene.points, holds (old hj) hc]; rfl
    have dealt : (w.put k ω).dealt ρ a.transcript = (Later.scene ρ w a κ h).dealt ω := by
      funext b
      unfold World.dealt Scene.dealt through
      refine sum_congr rfl fun j hj => ?_
      have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
      rw [points b j this.1 (by simpa using this.2)]; rfl
    rw [dealt]
    exact and_congr_left' (forall_congr' fun b => exists_congr fun c => forall₂_congr fun j hj => forall_congr' fun hc => by
      rw [points b j hj hc]; rfl)
  · rw [World.pointsK, Scene.pointsK, holds (Packed.seats_sub b (List.mem_toFinset.2 hj)) hc]; rfl
theorem World.TidyF.scene_totals (i : w.index a.transcript = some k) : (w.put k ω).secrets a κ = (Later.scene ρ w a κ h).totals ω := by
  have e (j) (hj : j ∈ a.transcript.task.honest) : ((w.put k ω).peerRun a.transcript j).elim 0 (fun b => κ.out j ((w.put k ω).own b)) =
      κ.out j ((Later.scene ρ w a κ h).holds ω j) := by
    obtain ⟨b, m⟩ := hw.locked hG ha kept hj
    rw [← hw.scene_holds hG ha kept i hj, Later.holds_put_mate m.mate, put_mate, m.mate]; rfl
  funext x
  simp only [World.secrets, Scene.totals]
  rw [Later.total_congr fun j hj => e j (Later.honest_new hj), Later.total_congr (s := a.transcript.task.holders) fun j hj =>
    e j (Later.honest_old (sdiff_subset_sdiff (Task.holders_subset _) subset_rfl hj))]
  rfl
end
section
variable {z : Stand G} {a : PrepRun G} {κ : PrepResult G} {h : Party G} (fit : G.Fit) (hz : z.Tidy) (s : z.fallen ⊆ D) (ha : a ∈ z.w.runs)
include fit hz s ha
/-- The patch is due in each passed key generation or batch of the committee of j. -/
theorem Stand.Tidy.due (kept : a.result = some κ) (hj : j ∉ D) (bears : G.Bears (insert j D)) (com : G.committee j = a.transcript.task.committee)
    (old : a.transcript.task.receivers = ∅) (lead : @Task.IsLeader (Bad.of D) G a.transcript.task h) :
    Patch.Due D j (Later.scene Task.plan (z.w.frozen z.fallen D) a κ h) := by
  let _ := Bad.of D
  have hw : (z.w.frozen z.fallen D).TidyF Task.plan := World.TidyF.frozen s hz.tidy
  refine ⟨⟨fit, hj, bears, com⟩, ⟨rfl, old⟩, ?_, fun i hi => ?_⟩
  · exact hw.scene (a := z.w.freeze z.fallen D a) (fit.ok (bears.mono (subset_insert _ _))) (frozen_runs ▸ List.mem_map_of_mem ha) kept fit.fitting lead
  · rcases e : (z.w.frozen z.fallen D).peerRun a.transcript i with _ | b
    · simp only [Later.scene, World.sessionView, e, Option.elim]
    · obtain ⟨mem, seat, -, -⟩ := mate_spec e
      obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw mem
      rw [Later.scene_own e]
      exact f.early.2.2.1 fun t => hi (mate_task e ▸ seat ▸ t.2)
end
end MoulinHelped.Adaptive
