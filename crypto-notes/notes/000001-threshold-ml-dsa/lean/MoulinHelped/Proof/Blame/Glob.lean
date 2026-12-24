import MoulinHelped.Proof.Blame.EarlyBase
import MoulinHelped.Proof.Blame.GlobOnce
import MoulinHelped.Proof.Blame.GlobStep
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {w w' : World G} {a b : PrepRun G}

theorem reached_steady : Steady (strict G g) (Reached g) := fun x _ hz r hr =>
  Relation.ReflTransGen.tail hz ⟨x, by rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds], r.1, hr⟩
theorem Glob.step_above {x : Move G} {r} (h : r ∈ (step Task.plan (strict G g) x z).support) :
    z.2.1.stored ⊆ r.2.2.1.stored ∧ (r.2.2.2 = false → z.2.2 = false) := by
  rcases strict_step h with h | ⟨-, e, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · rw [h.above]; exact ⟨fun _ h => h, id⟩
  · exact ⟨recs_answer g _ (fits_padded g) x' _ _ h, fun h => e ▸ h⟩
  · exact ⟨recs_enter g _ _ _ _ h.enter, fun e => h.first.elim (fun h => h.2.2 ▸ e) fun h => (h.2.2.1 e).1⟩

theorem bad_steady (key : KeyInfo) (u : ℕ → Vals) : Steady (strict G g) (Bad g key u) := fun _ _ hz r hr => by
  obtain ⟨h1, h2⟩ := Glob.step_above hr
  rcases hz with hz | ⟨j, hj, y, hy, n⟩
  · exact .inl (by_contra fun e => by rw [h2 (by simpa using e)] at hz; cases hz)
  · exact .inr ⟨j, hj, y, h1 hy, n⟩

theorem Glob.share_mono {s s' : State G} (e : s.stored ⊆ s'.stored) {t : Task G} {j} (h : (s.share t j).isSome) : (s'.share t j).isSome := by
  cases t with
  | keygen ρ => rfl
  | _ =>
    simp only [State.share] at h ⊢
    split_ifs at h ⊢
    · simp only [Option.isSome_map, List.find?_isSome] at h ⊢
      exact h.imp fun y hy => ⟨e hy.1, hy.2⟩
    · rfl
theorem Glob.kept_spec (hw : w.Tidy Task.plan) (ha : a ∈ w.runs) (hk : a.result.isSome) : a.wait = none ∧ 3 ≤ a.transcript.past.length := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  have e := ((hw.runs c a hc).kept κ).1 hκ
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun k hk => ?_, by_contra fun n => ?_⟩
  · obtain ⟨s, hs⟩ := (hw.runs c a hc).wait k hk
    cases hs.symm.trans e
  · obtain ⟨s, k, hs, -⟩ := member_short (P := a.transcript.task.plan) (t := a.transcript.task) (i := a.party) (γ := a.transcript.gots)
      (by rw [Transcript.length_gots]; omega)
    cases hs.symm.trans e
theorem Glob.kept_long (hG : G.Ok) (hw : w.Tidy Task.plan) (ha : a ∈ w.runs) (hk : a.result.isSome) (h0 : a.transcript.task.slots ≠ 0) :
    18 ≤ a.transcript.past.length := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  have e := ((hw.runs c a hc).kept κ).1 hκ
  by_contra n
  have st := stages G a.transcript.task ⟨hG, (hw.runs c a hc).task.1, h0⟩ a.transcript.task.plan a.party a.transcript rfl
  dsimp only at st
  by_cases go : Goes a.transcript.task a.transcript.reply a.transcript.past.length
  · obtain ⟨k, hk'⟩ := (st.1 (by omega) go).1
    cases hk'.symm.trans e
  · have := st.2.2 (by rwa [min_eq_left (by omega)])
    cases this.symm.trans e
theorem Glob.kept_stays (hw : w.Tidy Task.plan) (e : w.Grows w') {c : ℕ} (ha : w.runs[c]? = some a) (hk : a.result.isSome) :
    w'.runs[c]? = some a := by
  obtain ⟨b, hb, -, -, -, -, -, -, -, h⟩ := e.runs c a ha
  rw [hb, h (Glob.kept_spec hw (List.mem_of_getElem? ha) hk).1]
theorem Glob.rid_suffix {d d' : Transcript G} (e : d'.task = d.task) (h : d.past <:+ d'.past) (n : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨l, hl⟩ := h
  rw [Transcript.sid, Transcript.sid, ← hl, List.getLast?_append_of_ne_nil _ n, e]
theorem Glob.lookup_suffix {l l' : List (SessionId G × Table G)} (h : l <:+ l') (n : (l'.map (·.1)).Nodup) {J} (hJ : (l.lookup J).isSome) :
    l'.lookup J = l.lookup J := by
  obtain ⟨x, rfl⟩ := h
  induction x with
  | nil => rfl
  | cons y x ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at n
    have : (J == y.1) = false := beq_eq_false_iff_ne.2 fun e => n.1 (by
      rw [← e, List.map_append]; exact List.mem_append_right _ (lookup_isSome_iff.1 hJ))
    rw [← ih n.2, List.cons_append, List.lookup, this]
theorem Glob.holds_stay (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (e : w.Grows w')
    (ha : a ∈ w.runs) (hk : a.result.isSome) {j} (hj : j ∈ a.transcript.task.parties \ G.corrupt) : w'.holds a.transcript j = w.holds a.transcript j := by
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨b, hb, -, len, -⟩ := passed G _ w hG hρ hw a ha κ hκ j (sdiff_subset_sdiff subset_union_left (Subset.refl _) hj)
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hb
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 m1
  have two : 2 ≤ b.transcript.past.length := by
    have h1 := PartySteps.length_sent_le (steps Task.plan b) b.transcript.gots
    rw [← (hw.runs c b hc).sent, List.length_map, List.length_reverse, Transcript.length_gots] at h1
    have := (Glob.kept_spec hw.toTidy ha hk).2
    omega
  have ne : b.transcript.past ≠ [] := fun h => by simp [h] at two
  obtain ⟨b', hb', b1, b2, b3, -, b5, b4, -⟩ := e.runs c b hc
  have rid := Glob.rid_suffix b2 b3 ne
  have long : (if b.transcript.task.slots = 0 then 2 else 10) ≤ b.transcript.past.length := by
    split_ifs with h0
    · exact two
    · have h1 := PartySteps.length_sent_le (steps Task.plan b) b.transcript.gots
      rw [← (hw.runs c b hc).sent, List.length_map, List.length_reverse, Transcript.length_gots] at h1
      have := Glob.kept_long hG hw.toTidy ha hk (by rwa [← Transcript.t_of_rid m3 m4])
      omega
  obtain ⟨I, hI, hl⟩ := World.index_isSome_iff.1 ((hw.runs c b hc).mate ne).2
  rw [World.holds, World.holds, Option.mem_def.1 hb, mate_eq hw'.toTidy (List.mem_of_getElem? hb') (b1.trans m2) (rid ▸ m3) (rid.trans m4)]
  simp only [Option.elim, World.own, rid, hI, b1, e.handed hc hb' long, (b4 two).2, b5 ne, Option.bind_some,
    Glob.lookup_suffix e.tables hw'.tables hl]
def World.Fits (w : World G) (d : Transcript G) : Prop :=
  ∃ c, ∀ j ∈ d.task.parties \ G.corrupt, w.points Task.plan d true j = curve d.task.f c (G.point j)
theorem World.Fits.rid {d d' : Transcript G} (h : w.Fits d) (hd : d.sid.isSome) (e : d.sid = d'.sid) : w.Fits d' := by
  simpa only [World.Fits, World.points, World.holds, World.peerRun, ← Transcript.t_of_rid hd e, ← e] using h
def World.FitsK (w : World G) (d : Transcript G) : Prop := ∃ c, ∀ j ∈ d.task.holders \ G.corrupt,
  cut (place d.task true 11, (count d.task true).2 - 16) (w.pointsK d true j) = curve d.task.f c (G.point j)
theorem World.FitsK.rid {d d' : Transcript G} (h : w.FitsK d) (hd : d.sid.isSome) (e : d.sid = d'.sid) : w.FitsK d' := by
  simpa only [World.FitsK, World.pointsK, World.holds, World.peerRun, ← Transcript.t_of_rid hd e, ← e] using h

def World.Came (w : World G) (j : Party G) (no : ℕ) : Prop :=
  ∃ b ∈ w.runs, b.party = j ∧ b.result.isSome ∧ ∃ I, b.transcript.sid = some I ∧ (w.committed.map (·.1))[no]? = some I
theorem World.Came.grows (hw : w.Tidy Task.plan) (e : w.Grows w') (j no) (h : w.Came j no) : w'.Came j no := by
  obtain ⟨b, hb, h1, h2, I, h3, h4⟩ := h
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨l, hl⟩ := e.passed
  refine ⟨b, List.mem_of_getElem? (Glob.kept_stays hw e hc h2), h1, h2, I, h3, ?_⟩
  rw [← hl, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1, h4]
def Glob.Core (g : Oracles) (z : St (later G g)) : Prop := Glob g z ∧ z.2.1.Once z.1.Came

theorem Glob.core_steady (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) : Steady (strict G g) (Glob.Core g) := fun x z ⟨hz, ho⟩ r hr => by
  have sane := sane_steady hG hρ x z hz.sane r hr
  have grows := grows_step hG hρ hz.sane hr
  obtain ⟨recs, lost⟩ := Glob.step_above hr
  have old (e : r.2.2.2 = false) {a : PrepRun G} (ha : a ∈ z.1.runs) (hk : a.result.isSome) (hn : a.transcript.task.receivers = ∅) (h0 : a.transcript.task.slots = 0) :
      r.2.1.Fits a.transcript := by
    obtain ⟨c, hc⟩ := hz.firm (lost e) a ha hk hn h0
    exact ⟨c, fun j hj => by rw [← hc j hj, World.points, World.points, Glob.holds_stay hG hρ hz.sane sane grows ha hk hj]⟩
  have oldK (e : r.2.2.2 = false) {a : PrepRun G} (ha : a ∈ z.1.runs) (hk : a.result.isSome) (h0 : a.transcript.task.slots ≠ 0) :
      r.2.1.FitsK a.transcript := by
    obtain ⟨c, hc⟩ := hz.packed (lost e) a ha hk h0
    exact ⟨c, fun j hj => by rw [← hc j hj, World.pointsK, World.pointsK, Glob.holds_stay hG hρ hz.sane sane grows ha hk
      (sdiff_subset_sdiff (Task.holders_subset _) (Subset.refl _) hj)]⟩
  have more := ho.mono (World.Came.grows hz.sane.toTidy grows)
  rcases strict_step hr with h | ⟨e, -, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · have once : r.2.2.1.Once r.2.1.Came := by rw [h.above]; exact more
    refine ⟨⟨sane, h.passed ▸ hz.zero, fun b hb => ?_, fun e b hb hk hn h0 => ?_, once.single, fun e b hb hk h0 => ?_⟩, once⟩
    all_goals obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    · rcases h.runs c b hc with ⟨a, ha, h1, h2, -⟩ | h'
      · rw [h1, h2]; exact Glob.share_mono recs (hz.shares a (List.mem_of_getElem? ha))
      · exact Glob.share_mono recs h'.2
    · rcases h.runs c b hc with ⟨a, ha, -, -, h3⟩ | h'
      · cases hc.symm.trans (Glob.kept_stays hz.sane.toTidy grows ha (h3 ▸ hk))
        exact old e (List.mem_of_getElem? ha) hk hn h0
      · rw [h'.1] at hk; cases hk
    · rcases h.runs c b hc with ⟨a, ha, -, -, h3⟩ | h'
      · cases hc.symm.trans (Glob.kept_stays hz.sane.toTidy grows ha (h3 ▸ hk))
        exact oldK e (List.mem_of_getElem? ha) hk h0
      · rw [h'.1] at hk; cases hk
  · have once := more.answer x' _ h
    exact ⟨⟨sane, e ▸ hz.zero, fun b hb => Glob.share_mono recs (hz.shares b (e ▸ hb)), fun e' b hb => old e' (e ▸ hb),
      once.single, fun e' b hb => oldK e' (e ▸ hb)⟩, once⟩
  · obtain ⟨v, -, hb⟩ := h.form
    have b1 : b.party = a.party := by rw [hb]; rfl
    have b2 : b.transcript.task = a.transcript.task := by rw [hb]; rfl
    have b3 : b.result.isSome := by rw [hb]; rfl
    have ha := List.mem_of_getElem? h.get
    have mem : b ∈ r.2.1.runs := by rw [h.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 h.get).1 _
    obtain ⟨a', ha', tk, -⟩ := hears_inr.1 h.hears
    cases h.get.symm.trans ha'
    obtain ⟨k, s, y, hk, -, -, hq⟩ := take_inr.1 tk
    have ne : a.transcript.past ≠ [] := fun e => by
      obtain ⟨s', k', e'⟩ := early_fly hz.sane.toTidy h.get (by simp [e]) hk r' (if s.spread then p.received false else r'.list)
      rw [e'] at hq; cases hq
    have rid : a.transcript.sid = some I := by rw [← h.rid, Glob.rid_suffix b2 (by rw [hb]; exact List.suffix_cons _ _) ne]
    have hI : I ∈ r.2.1.committed.map (·.1) := (sane.passed.2 I).2 ⟨b, mem, h.rid, b3⟩
    have once : r.2.2.1.Once r.2.1.Came := by
      refine ho.enter _ (by
          show b.transcript.afterCommit.task.Ok
          rw [Transcript.after_t, b2]; exact ((hz.sane.runs c a h.get).task.1).after hG) ?_
        (World.Came.grows hz.sane.toTidy grows) ⟨b, mem, rfl, b3, I, h.rid, List.getElem?_idxOf hI⟩ _ h.enter
      rintro ⟨a₀, h0, h1, h2, I₀, h3, h4⟩
      obtain ⟨l, hl⟩ := grows.passed
      have : I₀ = I := by
        have h5 := List.getElem?_idxOf hI
        rw [← hl, List.map_append, List.getElem?_append_left (by rw [← List.map_append, hl]; exact (List.getElem?_eq_some_iff.1 h4).1),
          ← List.map_append, hl] at h5
        exact Option.some.inj (h4.symm.trans h5)
      cases mate_unique hz.sane.toTidy h0 ha (h1.trans b1) (by rw [h3]; rfl) (by rw [h3, rid, this])
      rw [(Glob.kept_spec hz.sane.toTidy ha h2).1] at hk; cases hk
    refine ⟨⟨sane, fun y hy => ?_, fun b' hb' => ?_, fun e b' hb' hk' hn h0 => ?_, once.single, fun e b' hb' hk' h0 => ?_⟩, once⟩
    · rcases h.first with h' | h'
      · exact hz.zero y (h'.2.1 ▸ hy)
      · rw [h'.2.1, List.mem_append, List.mem_singleton] at hy
        exact hy.elim (hz.zero y) fun e => by rw [e]
    · rw [h.runs] at hb'
      rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
      · exact Glob.share_mono recs (hz.shares b' hb')
      · rw [b1, b2]; exact Glob.share_mono recs (hz.shares a ha)
    · rw [h.runs] at hb'
      rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
      · exact old e hb' hk' hn h0
      rcases h.first with h' | h'
      · obtain ⟨a₀, m0, h1, h2⟩ := (hz.sane.passed.2 I).1 (by
          obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 h'.1
          exact List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩)
        have e' : a₀.transcript.sid = b'.transcript.sid := h1.trans h.rid.symm
        have et := Transcript.t_of_rid (by rw [h1]; rfl) e'
        exact (old e m0 h2 (by rw [et]; exact hn) (by rw [et]; exact h0)).rid (by rw [h1]; rfl) e'
      · obtain ⟨c', hc'⟩ := ((h'.2.2.1 e).2.1 h0 hn).1 true
        exact ⟨c', fun j hj => hc' j (by simpa [Task.dealtTo, hn] using (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2⟩
    · rw [h.runs] at hb'
      rcases List.mem_or_eq_of_mem_set hb' with hb' | rfl
      · exact oldK e hb' hk' h0
      rcases h.first with h' | h'
      · obtain ⟨a₀, m0, h1, h2⟩ := (hz.sane.passed.2 I).1 (by
          obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 h'.1
          exact List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩)
        have e' : a₀.transcript.sid = b'.transcript.sid := h1.trans h.rid.symm
        have et := Transcript.t_of_rid (by rw [h1]; rfl) e'
        exact (oldK e m0 h2 (by rw [et]; exact h0)).rid (by rw [h1]; rfl) e'
      · obtain ⟨c', hc'⟩ := ((h'.2.2.1 e).2.2 h0).1 true
        exact ⟨c', fun j hj => hc' j (Finset.mem_sort _ |>.2 (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2⟩

theorem Glob.core (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (h : Reached g z) : Glob.Core g z :=
  (Glob.core_steady hG hρ).free h ⟨⟨(keeps G _ hG hρ).1, nofun, nofun, fun _ => nofun, fun _ _ _ _ => nofun, fun _ => nofun⟩,
    ⟨nofun, nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, nofun, fun _ _ => nofun⟩⟩
theorem glob (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (h : Reached g z) : Glob g z := (Glob.core hG hρ h).1
theorem reached_reports (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (h : Reached g z) :
    ∀ x ∈ z.2.1.reports, (G.members x.2.committee).Nonempty := (Glob.core hG hρ h).2.reports
end MoulinHelped
