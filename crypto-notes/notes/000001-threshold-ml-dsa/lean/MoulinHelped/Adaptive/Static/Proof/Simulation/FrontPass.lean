-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FrontPass`.
import MoulinHelped.Adaptive.Static.Proof.Invariants.Passed
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
import MoulinHelped.Adaptive.Static.Proof.Simulation.FrontBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.FrontOuts
open MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {w : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem front_task {d : Transcript G} (h : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl
theorem rids_le (l : List (SessionId G)) (hl : l.Nodup) (p : PrepRun G → Bool) (h : ∀ I ∈ l, ∃ b ∈ w.runs, p b ∧ b.transcript.sid = some I) :
    l.length ≤ w.runs.countP p := by
  have sub : l.map some ⊆ (w.runs.filter p).map (·.transcript.sid) := fun o ho => by
    obtain ⟨I, hI, rfl⟩ := List.mem_map.1 ho
    obtain ⟨b, hb, hp, e⟩ := h I hI
    exact List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, hp⟩, e⟩
  have := ((hl.map (Option.some_injective _)).subperm sub).length_le
  simpa only [List.length_map, List.countP_eq_length_filter] using this
theorem passed_lock (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hw : w.Sane Task.plan) (ha : a ∈ w.runs)
    (hκ : a.result = some κ) : a.log.length = a.transcript.past.length ∧ 3 ≤ a.transcript.past.length ∧ ∃ y, a.log.reverse[a.transcript.past.length - 1]? = some y ∧
      (a.transcript.task.slots = 0 → ∃ echo κ', y.1.echo = echo ∧ (Task.plan a.transcript.task).stage a.transcript.task
        (a.transcript.upto (a.transcript.past.length - 1)).gots = some (.inl (.lock echo κ'))) := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  obtain ⟨b, hb, hl, hn, -⟩ := passed G _ w hG hρ hw a ha κ hκ a.party f.task.2
  obtain rfl : a = b := Option.some.inj ((f.mate (Transcript.rid_isSome.1 ((mate_spec hb).2.2.2 ▸ (mate_spec hb).2.2.1))).1.symm.trans hb)
  obtain ⟨y, hy, hs⟩ := hl
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  obtain ⟨h1, h2, -, h3⟩ := front_lock hG hw.toTidy hc hm hs
  obtain rfl : m = a.transcript.past.length - 1 := by omega
  exact ⟨hn, by split at h2 <;> omega, y, hm, fun h0 => let ⟨e, k, h4, h5⟩ := h3 h0; ⟨e, k, h5, h4⟩⟩
theorem passed_seat (hG : G.Ok) (hw : w.Tidy Task.plan) (ha : a ∈ w.runs) (hκ : a.result = some κ) :
    a.party ∈ (a.transcript.task.holders ∪ a.transcript.task.receivers) \ G.corrupt := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := (hw.runs c a hc).task.2
  by_cases h0 : a.transcript.task.slots = 0
  · rwa [Task.holders_plain h0]
  · exact mem_sdiff.2 ⟨mem_union_left _ (at_pass hG hw ha h0 hκ).2.1, (mem_sdiff.1 f).2⟩
theorem rid_of_after (hG : G.Ok) (hw : w.Tidy Task.plan) {D D' : Due G} (h : w.Pays D) (h' : w.Pays D')
    (e : D.base.afterCommit.sid = D'.base.afterCommit.sid) : D.base.sid = D'.base.sid := by
  have named {D : Due G} (h : w.Pays D) {j} (hj : D.base.task.IsLeader j) : ∃ (c : ℕ) (b : PrepRun G) (I : SessionId G), w.runs[c]? = some b ∧
      b.transcript.sid = some I ∧ D.base.sid = some I ∧ D.base.afterCommit.sid = some I.after ∧ I.after.2.1 j = some (.inl c) := by
    have kp := mem_sdiff.1 (leads_holder hj)
    obtain ⟨b, hb, -⟩ := h.seats j (mem_sdiff.2 ⟨mem_union_left _ (Task.holders_subset _ kp.1), kp.2⟩)
    obtain ⟨hm, hs, hr, er⟩ := mate_spec hb
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hr
    refine ⟨c, b, I, hc, hI, er ▸ hI, Transcript.after_rid (er ▸ hI), ?_⟩
    have tI : I.1 = D.base.task := front_task (er ▸ hI)
    obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.1 hI
    have n := ((hw.runs c b hc).nonce r hr').1
    dsimp only at tI
    subst hs
    simp only [SessionId.after, tI, n]
    rw [if_pos (mem_union_left _ kp.1), if_pos (mem_union_left _ (Task.holders_subset _ kp.1))]
  obtain ⟨j, hj⟩ := leads_exists hG h.ok
  obtain ⟨c, b, I, hc, h1, h2, h3, h4⟩ := named h hj
  have et : D.base.task.afterCommit = D'.base.task.afterCommit := by
    rw [← Transcript.after_t, ← Transcript.after_t]; exact Transcript.t_of_rid (by rw [h3]; rfl) e
  obtain ⟨c', b', I', hc', h1', h2', h3', h4'⟩ := named h'
    ((Task.after_leads _ j).1 (et ▸ (Task.after_leads _ j).2 hj))
  rw [Option.some.inj (h3.symm.trans (e.trans h3')), h4'] at h4
  obtain rfl : c' = c := Sum.inl.inj (Option.some.inj h4)
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  rw [h2, h2', ← h1, ← h1']

theorem firsts_of (passed : AllCommitted) (planned : Planned) : Firsts := by
  intro G w ds a κ I s hG sane owes ha hκ hI
  have hρ := planned G hG
  have hw := sane 0
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  have ok := f.task.1
  obtain ⟨hlog, h3, y, -, hst⟩ := passed_lock passed hG hρ hw ha hκ
  have len := upto_length (d := a.transcript) (n := a.transcript.past.length - 1) (by omega)
  have rid := rid_upto (d := a.transcript) (n := a.transcript.past.length - 1) (by omega) (by omega)
  have shape (h0 : a.transcript.task.slots = 0) := stage_kept ((member_done h0).1 ((f.kept κ).1 hκ))
  have pack (h0 : a.transcript.task.slots ≠ 0) := at_pass hG hw.toTidy ha h0 hκ
  have last (h0 : a.transcript.task.slots = 0) (hn : a.transcript.task.receivers = ∅) : ∃ out, κ = (Task.plan a.transcript.task).ended a.transcript.task out (a.transcript.reply 3) ∧
      (∀ x k, Below (if · then (Task.plan a.transcript.task).kept else 0) (out.shared x k)) ∧
      (∀ τ, (out.revealed τ).isSome → τ < a.transcript.task.attempts) ∧ out.shared .wideMask = 0 ∧ out.shared .part = 0 := by
    obtain ⟨z, hz, e⟩ := (shape h0).1 hn
    simp only [Plan.trace, h3, if_true, Option.mem_def] at hz
    have l := walk_last _ _ _ _ z _ _ _ hz ((hρ _ ok h0).within _ _)
    exact ⟨z.1, e, l.1, fun τ h => (l.2 τ h).1, walk_gives _ _ _ _ z hz (plan_gives _ _ _)⟩
  have mates := passed G _ _ hG hρ hw a ha κ hκ
  have pays : w.Pays (w.due a κ s) := by
    refine ⟨ok, ⟨len.symm ▸ by omega, fun hn => ?_⟩, fun τ h => ?_, fun j hj => ?_, fun h0 => len.trans (by rw [(pack h0).1])⟩
    · by_cases h0 : a.transcript.task.slots = 0
      · obtain ⟨echo, κ', -, hst⟩ := hst h0
        have := front_long hn hst
        rwa [Transcript.length_gots] at this
      · exact len.symm ▸ by rw [(pack h0).1]; omega
    · by_cases h0 : a.transcript.task.slots = 0
      swap
      · rw [World.due, (pack h0).2.2.2.1] at h
        by_contra lt
        change ¬ τ < a.transcript.task.attempts at lt
        simp only [ended, outs, coinOf, if_neg lt] at h
        cases h
      by_cases hn : a.transcript.task.receivers = ∅
      · obtain ⟨out, rfl, -, h', -⟩ := last h0 hn
        exact h' τ h
      · rw [World.due, (shape h0).2 hn] at h; cases h
    · obtain ⟨b, hb, hl, hn, hu, hk⟩ := mates j hj
      have hb' : w.peerRun a.transcript j = some b := hb
      refine ⟨b, (mate_of_rid rid j).trans hb', hl, ?_, ?_, κ, rfl, ?_, ?_⟩
      · show _ = (a.transcript.upto _).past.length + 1
        omega
      · show b.transcript.upto (a.transcript.upto _).past.length = _
        rw [len]; exact hu
      · simp only [World.due, hb', Option.elim]; rfl
      · rw [hu] at hk; exact hk
  have nodup := hw.passed.1
  have runs (J) (hJ : J ∈ (w.with I 0).committed.map (·.1)) := (hw.passed.2 J).1 hJ
  refine ⟨fun v => ?_, ?_, ?_, ?_, fun j => ?_, fun mem => ?_, fun sound hn => ?_⟩
  · refine List.rel_append (owes.imp fun _ _ h => ⟨h.1, h.2.ok, h.2.long, h.2.told, h.2.seats, h.2.packed⟩) ?_
    exact .cons ⟨rid.trans hI, pays.ok, pays.long, pays.told, pays.seats, pays.packed⟩ .nil
  · have := rids_le (w := w.with I 0) _ nodup (fun _ => true) fun J hJ => (runs J hJ).imp fun b h => ⟨h.1, rfl, h.2.1⟩
    have h' := hw.count.1
    simp only [World.with, List.length_map, List.length_append, List.length_singleton, List.countP_true] at this h'
    omega
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (f.mate (Transcript.rid_isSome.1 (by rw [hI]; rfl))).2
    refine ⟨n, hn, ?_⟩
    simp only [World.index, hI, Option.bind_some] at hn
    have := (List.idxOf?_eq_some_iff.1 hn).1
    simp only [List.length_map, List.length_reverse] at this
    exact this.trans_le (hw.count.2.1.trans (List.countP_le_length.trans hw.count.1))
  · have := rids_le (w := w.with I 0) _ (nodup.filter fun J => J.1.cap.1 = a.transcript.task.cap.1)
      (fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = a.transcript.task.cap.1) fun J hJ => by
        obtain ⟨hJ, hcap⟩ := List.mem_filter.1 hJ
        obtain ⟨b, hb, e, hk⟩ := runs J hJ
        obtain ⟨κb, hκb⟩ := Option.isSome_iff_exists.1 hk
        obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hb
        obtain ⟨h, hh⟩ := leads_exists hG (hw.runs cb b hcb).task.1
        have hm := leads_holder hh
        obtain ⟨e', he', -⟩ := passed G _ _ hG hρ hw b hb κb hκb h
          (mem_sdiff.2 ⟨mem_union_left _ (Task.holders_subset _ (mem_sdiff.1 hm).1), (mem_sdiff.1 hm).2⟩)
        refine ⟨e', (mate_spec he').1, ?_, (mate_spec he').2.2.2.trans e⟩
        rw [decide_eq_true_eq, mate_task he', (mate_spec he').2.1, ← front_task e]
        exact ⟨(front_task e).symm ▸ hh, of_decide_eq_true hcap⟩
    have h' := hw.count.2.2 a.transcript.task
    rw [← List.countP_eq_length_filter, List.countP_map] at this
    simp only [World.with, List.countP_append, List.countP_singleton, Function.comp_def, front_task hI, decide_true, if_true]
      at this h'
    omega
  · simp only [World.due]
    rcases w.peerRun a.transcript j with _ | b
    · exact ⟨rfl, fun _ => rfl⟩
    simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne (show Output.wideMask ≠ .pad from nofun),
      Pi.single_eq_of_ne (show Output.part ≠ .pad from nofun), add_zero]
    by_cases h0 : a.transcript.task.slots = 0
    swap
    · rw [(pack h0).2.2.2.1]
      exact ⟨funext fun k => Prod.ext rfl rfl, fun _ => funext fun k => Prod.ext rfl rfl⟩
    by_cases hn : a.transcript.task.receivers = ∅
    · obtain ⟨out, rfl, -, -, h1, h2⟩ := last h0 hn
      exact ⟨funext fun k => by simp [Plan.ended, h1, Plan.eval], fun _ => funext fun k => by simp [Plan.ended, h2, Plan.eval]⟩
    · rw [(shape h0).2 hn]
      exact ⟨rfl, fun h => (hn h).elim⟩
  · obtain ⟨D', hD', e⟩ := List.mem_map.1 mem
    obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem hD'
    have x := owes.get lt (owes.length_eq ▸ lt)
    have lift {D : Due G} (h : w.Pays D) : (w.with I 0).Pays D := ⟨h.ok, h.long, h.told, h.seats, h.packed⟩
    have := (rid.trans hI).symm.trans ((rid_of_after hG hw.toTidy (lift x.2) (lift pays) e).symm.trans x.1)
    rw [World.with, List.map_append, List.nodup_append] at nodup
    exact nodup.2.2 _ (List.mem_map_of_mem (List.get_mem _ _)) I (by simp) (Option.some.inj this).symm
  · have go {c' : ℕ → OutputShares} (h : ∀ j ∈ a.transcript.task.holders \ G.corrupt, ∀ x,
        κ.out j (w.holds a.transcript j) x = curve a.transcript.task.f (c' · x) (G.point j)) : ∀ j ∈ a.transcript.task.holders \ G.corrupt, ∀ x ≠ .pad,
        (w.due a κ s).raw j x = curve a.transcript.task.f (c' · x) (G.point j) := fun j hj x hx => by
      obtain ⟨b, hb, -⟩ := mates j (mem_sdiff.2 ⟨mem_union_left _ (Task.holders_subset _ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩)
      have hb' : w.peerRun a.transcript j = some b := hb
      have := h j hj x
      simp only [World.holds, hb', Option.elim] at this
      simp only [World.due, hb', Option.elim, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
      exact this
    by_cases h0 : a.transcript.task.slots = 0
    · obtain ⟨out, rfl, below, -⟩ := last h0 hn
      obtain ⟨cs, hcs⟩ := (sound.1 h0 hn).1 true
      obtain ⟨c', hc'⟩ := ended_curve (a.transcript.reply 3) below cs
      exact ⟨c', go fun j hj => hc' j _ (hcs j (by simpa [Task.dealtTo, hn] using Task.holders_subset _ (mem_sdiff.1 hj).1)
        (mem_sdiff.1 hj).2)⟩
    · obtain ⟨cs, hcs⟩ := (sound.2 h0).1 true
      obtain ⟨c', hc'⟩ := packed_curve ⟨hG, ok, h0⟩ ((pack h0).2.2.1 3 (by omega)) cs
      rw [← (pack h0).2.2.2.1] at hc'
      exact ⟨c', go fun j hj => hc' j _ (hcs j (by simpa [dealtTo] using (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2)⟩

theorem lookup_idxOf {α β : Type} [BEq α] [LawfulBEq α] {x : α} : ∀ {l : List (α × β)}, x ∈ l.map (·.1) →
    ∃ v, l[(l.map (·.1)).idxOf x]? = some (x, v) ∧ l.lookup x = some v
  | [], h => by simp at h
  | (y, v) :: l, h => by
    by_cases e : x = y
    · subst e; exact ⟨v, by simp, by simp⟩
    · obtain ⟨u, h1, h2⟩ := lookup_idxOf (l := l) ((List.mem_cons.1 h).resolve_left e)
      refine ⟨u, ?_, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact h2⟩
      rw [List.map_cons, List.idxOf_cons_ne _ (Ne.symm e)]
      exact h1

theorem enters_of (passed : AllCommitted) (planned : Planned) : Enters := by
  intro G w ds a κ I hG hw owes ha hκ hI
  have hρ := planned G hG
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  obtain ⟨hlog, h3, y, hy, hst⟩ := passed_lock passed hG hρ hw ha hκ
  have seat := passed_seat hG hw.toTidy ha hκ
  obtain ⟨v, hv, hl⟩ := lookup_idxOf ((hw.passed.2 I).2 ⟨a, ha, hI, by rw [hκ]; rfl⟩)
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hv
  have lt' := lt.trans_eq owes.length_eq.symm
  have rel := owes.get lt' lt
  simp only [List.get_eq_getElem, e] at rel
  generalize hD : ds[(w.committed.map (·.1)).idxOf I] = D at rel
  obtain ⟨rid, pays⟩ := rel
  have er : D.base.sid = a.transcript.sid := rid.trans hI.symm
  have et : D.base.task = a.transcript.task := Transcript.t_of_rid (by rw [rid]; rfl) er
  have mate : w.peerRun D.base a.party = some a := (mate_of_rid er _).trans (f.mate (Transcript.rid_isSome.1 (by rw [hI]; rfl))).1
  obtain ⟨b, hb, -, hn, hu, κ₁, h1, h2, h4⟩ := pays.seats a.party (et.symm ▸ f.task.2)
  obtain rfl : a = b := Option.some.inj (mate.symm.trans hb)
  have len : a.transcript.past.length = D.base.past.length + 1 := hlog.symm.trans hn
  have same : κ₁ = κ := by
    obtain ⟨-, k, hk⟩ := log_flight hw.toTidy hc hy
    rw [len, Nat.add_sub_cancel, hu] at hk
    have hg : a.transcript.gots = D.base.gots ++ a.transcript.gots.drop D.base.past.length := by
      rw [← hu, Transcript.gots_upto, hu, List.take_append_drop]
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 (show (a.transcript.gots.drop D.base.past.length).length = 1 by
      rw [List.length_drop, Transcript.length_gots]; omega)
    have done := (f.kept κ).1 hκ
    rw [hg, hr, PartySteps.after_append, hk, PartySteps.after_fly_cons, PartySteps.after_nil, h4 _ _ k _ hk, et, if_pos (mem_sdiff.1 seat).1] at done
    cases done; rfl
  subst same
  refine ⟨_, D, v, by rw [List.getElem?_eq_getElem lt', hD], hv, ?_, len, hu, seat, ?_⟩
  · simp only [World.entryAt, hl, Option.getD_some, World.of, h1, ← h2, et, Entry.mk.injEq, true_and, and_true]
    exact List.countP_congr fun y _ => by generalize y.1.1 = t; cases t <;> rfl
  · intro hne i hi hia
    obtain ⟨echo, κ', hecho, hst⟩ := hst (Task.plain_of_new hne)
    have two : a.transcript.past.length - 1 = 2 := by
      have hl := (Transcript.length_gots _).trans (upto_length (d := a.transcript) (n := a.transcript.past.length - 1) (by omega))
      rcases hg : (a.transcript.upto (a.transcript.past.length - 1)).gots with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [hg] at hst hl
      · cases hst
      · cases hst
      · exact hl.symm
      · simp [Plan.stage, hne] at hst
    have he := stage_lock_echo f.task.1 hst
    rw [two] at hy
    obtain ⟨r, hr⟩ : ∃ r, a.transcript.past.reverse[2]? = some r := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    have near : ¬ w.KeysDiffer a i := ((f.tested 2 r y hr hy).2 i (mem_sdiff.2 ⟨mem_erase.2 ⟨hia, by
      rw [hecho, he]; exact (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)).1 rfl
    refine ⟨fun ⟨b, hb, ap⟩ => near (Option.some.inj (mate.symm.trans hb) ▸ ap), fun ⟨b, hb, ap⟩ => near ?_⟩
    have sp := mate_spec hb
    rcases ap with ap | ⟨b', hb', ap⟩
    · exact .inr ⟨b, (mate_of_rid er i).symm.trans hb, ap⟩
    · obtain rfl : a = b' := Option.some.inj (mate.symm.trans ((mate_of_rid sp.2.2.2 _).symm.trans hb'))
      exact .inl (sp.2.1 ▸ ap)
end MoulinHelped.Adaptive
