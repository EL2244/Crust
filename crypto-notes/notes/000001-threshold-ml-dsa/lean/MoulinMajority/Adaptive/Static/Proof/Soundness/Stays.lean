-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.Stays`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Grow
import MoulinMajority.Adaptive.Static.Proof.Packed.StopPlan
import MoulinMajority.Adaptive.Static.Proof.Packed.StopRun
import MoulinMajority.Adaptive.Static.Proof.Soundness.RarePlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayFix
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayGrow
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayMate
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G}

theorem Stop.ridAt_grow (g : w.Grows w') {k : ℕ} {I : SessionId G} (hk : w.ridAt k = some I) : w'.ridAt k = some I := by
  obtain ⟨m, hm⟩ := g.tables
  rcases e : w.tables.reverse[k]? with _ | p
  · simp [World.ridAt, e] at hk
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 e
  simp only [World.ridAt, ← hm, List.reverse_append, List.getElem?_append_left hlt]
  exact hk
theorem Stop.dg_grow {a b : PrepRun G} {xs : List (Broadcast G)} (s2 : b.transcript.task = a.transcript.task) (hxs : xs ++ a.transcript.past = b.transcript.past) :
    b.transcript = ⟨a.transcript.task, xs ++ a.transcript.past⟩ := by
  rcases e : b.transcript with ⟨t', p'⟩
  rw [e] at s2 hxs
  simp only at s2 hxs
  rw [s2, hxs]
theorem Stop.dead_grow (g : w.Grows w') {I : SessionId G} (h : w.DeadAt I) : w'.DeadAt I := by
  obtain ⟨a, ha, hr, hd⟩ := h
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb, s1, s2, ⟨xs, hxs⟩, -, s5, -, -, s8⟩ := g.runs c a hc
  rcases hd with ⟨hwn, hnl⟩ | ⟨hn, j, hj, hja, hnm⟩
  · have e := s8 (Option.isNone_iff_eq_none.1 hwn)
    subst e
    exact ⟨b, List.mem_of_getElem? hb, hr, .inl ⟨hwn, hnl⟩⟩
  · have hne : a.transcript.past ≠ [] := Transcript.rid_isSome.1 (by rw [hr]; rfl)
    have hrb : b.transcript.sid = a.transcript.sid := by rw [Stop.dg_grow s2 hxs]; exact Stop.rid_append xs hne
    exact ⟨b, List.mem_of_getElem? hb, hrb.trans hr, .inr ⟨s2 ▸ hn, j, s2 ▸ hj, s1 ▸ hja, (s5 hne).symm ▸ hnm⟩⟩
theorem Stop.coinSeen_append (t : Task G) {γ : List (Broadcast G)} (δ : List (Broadcast G)) {n : ℕ} (hn : n < γ.length) :
    Stop.coinSeen t (γ ++ δ) n = Stop.coinSeen t γ n := by
  simp only [Stop.coinSeen, List.getElem?_append_left hn]
theorem Stop.sumsSeen_append {γ : List (Broadcast G)} (δ : List (Broadcast G)) {n : ℕ} (hn : n < γ.length) :
    Stop.sumsSeen (γ ++ δ) n = Stop.sumsSeen γ n := by
  funext m
  simp only [Stop.sumsSeen, List.getElem?_append_left hn]
theorem Stop.badP_append {d : Transcript G} (l : List OpenedRelation) {γ : List (Broadcast G)} (δ : List (Broadcast G)) {v : ℕ} (hv : v < 3)
    (hp : Stop.place v ≤ γ.length) : w.badP ρ d l (γ ++ δ) v = w.badP ρ d l γ v := by
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · show (if w.FitP ρ d then (ρ d.task).Bad0 (w.dealtP ρ d) l else w.rootsP ρ d) =
      (if w.FitP ρ d then (ρ d.task).Bad0 (w.dealtP ρ d) l else w.rootsP ρ d)
    rfl
  · have hp' : 2 ≤ γ.length := by simpa [Stop.place] using hp
    show (ρ d.task).Bad1 (w.dealtP ρ d) l (Stop.coinSeen d.task (γ ++ δ) 0).1 (Stop.sumsSeen (γ ++ δ) 1) =
      (ρ d.task).Bad1 (w.dealtP ρ d) l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1)
    rw [Stop.coinSeen_append d.task δ (show 0 < γ.length by omega), Stop.sumsSeen_append δ (show 1 < γ.length by omega)]
  · have hp' : 4 ≤ γ.length := by simpa [Stop.place] using hp
    show (ρ d.task).Bad2 (w.dealtP ρ d) l (Stop.coinSeen d.task (γ ++ δ) 0).1 (Stop.sumsSeen (γ ++ δ) 1)
        (Stop.coinSeen d.task (γ ++ δ) 2).1 (Stop.sumsSeen (γ ++ δ) 3) =
      (ρ d.task).Bad2 (w.dealtP ρ d) l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1) (Stop.coinSeen d.task γ 2).1 (Stop.sumsSeen γ 3)
    rw [Stop.coinSeen_append d.task δ (show 0 < γ.length by omega), Stop.sumsSeen_append δ (show 1 < γ.length by omega),
      Stop.coinSeen_append d.task δ (show 2 < γ.length by omega), Stop.sumsSeen_append δ (show 3 < γ.length by omega)]

theorem Stop.lister_grow (reads : Halt.BadReads) (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) (hw' : w'.Sane ρ) (g : w.Grows w')
    {I : SessionId G} {v : ℕ} {a : PrepRun G} (hL : w.Lister ρ I v a) (hb : ¬ w.BadAt ρ v a) :
    ∃ b, w'.Lister ρ I v b ∧ ¬ w'.BadAt ρ v b := by
  have hmates := Stop.mates_of_lister hG hρ hw hL
  obtain ⟨hn, ha, hr, hd, hc, ⟨l, γ⟩, hy, hpl⟩ := hL
  have ht : I.1 = a.transcript.task := Stop.task_of_rid hr
  have hn' : a.transcript.task.receivers = ∅ := ht ▸ hn
  obtain ⟨c, hci⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb', s1, s2, ⟨xs, hxs⟩, -, -, -, -, -⟩ := g.runs c a hci
  have hdg := Stop.dg_grow s2 hxs
  have hne : a.transcript.past ≠ [] := Transcript.rid_isSome.1 (by rw [hr]; rfl)
  have hrb : b.transcript.sid = a.transcript.sid := by rw [hdg]; exact Stop.rid_append xs hne
  by_cases hk : a.transcript.task.slots = 0
  swap
  · have hkb : b.transcript.task.slots ≠ 0 := s2 ▸ hk
    have h11 := (Stop.came_packed ρ hk).1 ⟨_, hy, hpl⟩
    have hlen : a.transcript.past.length ≤ b.transcript.past.length := by rw [← hxs, List.length_append]; omega
    refine ⟨b, ⟨hn, List.mem_of_getElem? hb', hrb.trans hr, s1 ▸ hd, s1 ▸ hc, (Stop.came_packed ρ hkb).2 (by omega)⟩, fun e => hb ?_⟩
    refine (World.badAt_packed ρ w hk).2 ⟨by omega, (reads G _ ⟨hG, (hw.runs c a hci).task.1, hk⟩ _ (w'.pointsK b.transcript) _ b.transcript.reply v
      (fun bb j hj hC => ?_) fun n hn => ?_).1 (s2 ▸ ((World.badAt_packed ρ w' hkb).1 e).2)⟩
    · obtain ⟨m, hm, h2, h10⟩ := hmates j (ht ▸ Finset.mem_sdiff.2 ⟨Halt.seat_old hj, hC⟩)
      simp only [World.pointsK, s2]
      rw [← Stop.holds_grow hw.toTidy hw'.toTidy g hm h2 fun _ => h10 (ht ▸ hk)]
      simp only [World.holds, Stop.mate_congr hrb]
    · simp only [Transcript.reply, ← hxs, List.reverse_append]
      exact List.getD_append _ _ _ _ (by simp only [List.length_reverse]; omega)
  obtain ⟨o, ho⟩ : ∃ o, (ρ a.transcript.task).trace a.transcript = some (o, l, γ) := by
    simp only [Stop.heard_plain ρ hk, Option.mem_def, Option.map_eq_some_iff] at hy
    obtain ⟨⟨o, l', γ'⟩, h1, h2⟩ := hy
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨o, h1⟩
  have hyb : Stop.heard ρ b = some (l, γ ++ xs.reverse) := by
    simp only [Stop.heard_plain ρ (s2 ▸ hk : b.transcript.task.slots = 0), hdg, Stop.trace_append xs ho, Option.map_some]
  have hsp : Stop.SamePoints ρ w w' a.transcript b.transcript := by
    refine ⟨s2, fun bb j hj => ?_⟩
    obtain ⟨m, hm, h2, -⟩ := hmates j (ht ▸ hj)
    rw [Stop.points_congr s2 hrb]
    show (ρ a.transcript.task).points a.transcript.task j (w'.holds a.transcript j) bb = (ρ a.transcript.task).points a.transcript.task j (w.holds a.transcript j) bb
    rw [Stop.holds_grow hw.toTidy hw'.toTidy g hm h2 fun e => absurd (mate_task hm ▸ hk) e]
  refine ⟨b, ⟨hn, List.mem_of_getElem? hb', hrb.trans hr, s1 ▸ hd, s1 ▸ hc, (l, γ ++ xs.reverse), hyb, ?_⟩, ?_⟩
  · simp only [List.length_append] at hpl ⊢
    omega
  · rintro ⟨y, hy', hcond⟩
    rw [hyb, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    refine hb ⟨(l, γ), hy, ?_⟩
    rw [if_neg (not_not.2 (s2 ▸ hk))] at hcond
    rw [if_neg (not_not.2 hk)]
    by_cases hv : v < 3
    · rw [if_pos hv] at hcond ⊢
      rw [Stop.coinP_same hn' hsp, Stop.badP_same hn' hsp, Stop.badP_append l xs.reverse hv hpl] at hcond
      exact hcond
    · rw [if_neg hv] at hcond ⊢
      rw [Stop.coinQ_same hn' hsp, Stop.badQ_same hn' hsp] at hcond
      exact hcond
theorem Stop.stays (keeps : Keeps) (reads : Halt.BadReads) : Stop.Stays := by
  intro G ρ x w y I v hG hρ hw hm
  have hw' : y.2.Sane ρ := (keeps G ρ hG hρ).2.1 x w y hw hm
  have g : w.Grows y.2 := grows_move hG hρ hw hm
  refine ⟨fun hs => ?_, fun k hk => Stop.ridAt_grow g hk⟩
  rcases hs with hd | ⟨a, hL, hb⟩
  · exact .inl (Stop.dead_grow g hd)
  · obtain ⟨b, hL', hb'⟩ := Stop.lister_grow reads hG hρ hw hw' g hL hb
    exact .inr ⟨b, hL', hb'⟩
end MoulinMajority.Adaptive
