import MoulinHelped.Adaptive.Proof.WrapOnEnter
/-! # A reply to a run after the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {a a' b γ : OnlineRun G} {s : State G} {c : ℕ} {L : List (Task G)} {h : Held G} {w' : World G} {t : τ}
  {links : Pads G} {opened : List (Party G × Task G × ℕ)} {r : Broadcast G} {p : Private G}

theorem Homes.put (homes : Homes L s) (home : Home L b.own.1 b.transcript.task b.party) : Homes L (s.put c b) := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  exacts [homes x hx, home]
theorem get_put (hc : s.runs[c]? = some a) (b : OnlineRun G) : (s.put c b).runs[c]? = some b :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
theorem num_put : num C (s.put c b) c = num C s c ∧ gnum C (s.put c b) c = gnum C s c := by
  simp only [num, gnum, State.put, List.take_set_of_le le_rfl, and_self]
theorem veil_took : veilO C (a.took r) = heardO (veilO C a) r := by
  unfold veilO OnlineRun.took heardO; split_ifs <;> rfl
theorem veil_put : veilS C (s.put c (a.took r)) = { veilS C s with runs := (veilS C s).runs.set c (heardO (veilO C a) r) } := by
  simp only [veilS, State.put, List.map_set, veil_took]
theorem Far.put_out (far : Far K C s links opened h) (hc : s.runs[c]? = some a) (ha : a.party ∉ C) (e : b.party = a.party) (free : Free s c) :
    Far K C (s.put c b) links opened { h with s := h.s.put (num C s c) b } :=
  have hb : b.party ∉ C := e ▸ ha
  ⟨by simp only [State.put]; rw [filter_set_yes hc (by simpa using ha) (by simpa using hb), far.runs]; rfl, far.tags, far.stored, far.sessions,
    far.spent, by simp only [State.put]; rw [filter_set_no hc (by simpa using ha) (by simpa using hb)]; exact far.ghosts, far.fast.put hc e free⟩
theorem Cut.put_in {s' : State G} (cut : Cut C s s') (hc : s.runs[c]? = some a) (ha : a.party ∈ C) (hb : b.party ∈ C) : Cut C (s.put c b) s' :=
  ⟨by simp only [State.put]; rw [filter_set_no hc (by simpa using ha) (by simpa using hb), cut.runs], cut.tags, cut.stored, cut.sessions⟩
theorem filter_put (hc : s.runs[c]? = some a) (ha : a.party ∈ C) (hb : b.party ∈ C) :
    (s.put c b).runs.filter (·.party ∈ C) = (s.runs.filter (·.party ∈ C)).set (gnum C s c) b :=
  filter_set_yes hc (by simpa using ha) (by simpa using hb)
theorem Far.ghost (far : Far K C s links opened h) (hc : s.runs[c]? = some a) (ha : a.party ∈ C) : ∃ γ, h.ghosts[gnum C s c]? = some γ ∧ Ghost a γ :=
  forall₂_at far.ghosts (filter_at hc (by simpa using ha))
theorem lands_same (far : Far K C s links opened h) (homes : Homes L s) (inv : K.Inv t) (ρ : Response G) :
    Lands K C L links opened w' h h.used (ρ, s, t) ((ρ, veilS C s), w', h, t) := ⟨rfl, rfl, rfl, inv, far, homes, rfl, rfl, rfl⟩

theorem next_pair (S : Set K g C) (sub : F ⊆ C) (far : Far K C s links opened h) (homes : Homes L s) (inv : K.Inv t) :
    Pair (Lands K C L links opened w' h h.used) ((@State.answer (Bad.of F) G _ _ (K.hooks g C) (.next c r p) s t).map fun r => (r.1.1, r.1.2, r.2))
      (lawWith (K.static g C) (nextB g C F (veilS C s) c r p) (w', h, t)) := by
  have ev : (veilS C s).runs[c]? = (s.runs[c]?).map (veilO C) := List.getElem?_map
  have et : (veilS C s).tags = s.tags := rfl
  rw [@answer_next (Bad.of F), nextB, ev]
  rcases hc : s.runs[c]? with _ | a
  · exact (PMF.pure_map ..).symm ▸ Pair.pure (lands_same far homes inv _)
  simp only [Option.map_some, Option.elim_some]
  rw [← veil_put, @take_veil _ _ _ (Bad.of F), spoil_veil, veilO_who, num_veil.1, num_veil.2, et]
  have home : Home L (a.took r).own.1 (a.took r).transcript.task (a.took r).party := homes a (List.mem_of_getElem? hc)
  have sp := take_spoil sub a s.tags r p
  rw [← far.tags] at sp
  rcases hy : @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p with _ | v | q
  · exact (PMF.pure_map ..).symm ▸ Pair.pure (lands_same far homes inv _)
  · simp only [Option.elim_some, Sum.elim_inl, onK_pure, PMF.pure_map]
    have free := far.fast.free_wait hc (.inl (@take_wait _ _ (Bad.of F) _ _ _ _ hy))
    by_cases ha : a.party ∈ C
    · obtain ⟨γ, -, gh⟩ := far.ghost hc ha
      have once := gh.once (@take_wait _ _ (Bad.of F) _ _ _ _ hy)
      have cut := far.cut.put_in (b := a.took r) hc ha ha
      rw [if_pos ha]
      refine Pair.pure (lands_same ⟨cut.runs, cut.tags, cut.stored, cut.sessions, far.spent, ?_, far.fast.put hc rfl free⟩ (homes.put home) inv _)
      rw [filter_put (b := a.took r) hc ha ha]
      exact forall₂_left far.ghosts _ fun x => ⟨fun e => (nomatch e), fun e => by simp [OnlineRun.took, once] at e⟩
    · rw [if_neg ha, if_neg ha, lawWith_map, static_next, @reply_run _ _ _ (Bad.of C), @answer_next (Bad.of C), far.cut.at hc ha]
      simp only [sp, hy, onK_map, onK_pure, PMF.pure_map]
      exact Pair.pure ⟨rfl, rfl, rfl, inv, far.put_out hc ha rfl free, homes.put home, rfl, rfl, rfl⟩
  simp only [Option.elim_some, Sum.elim_inr, law_drive]
  have free := far.fast.free_wait hc (.inl (@take_wait _ _ (Bad.of F) _ _ _ _ hy))
  have hv : (veilS C (s.put c (a.took r))).runs[c]? = some (heardO (veilO C a) r) := by
    rw [← veil_took]; exact List.getElem?_map.trans (congrArg _ (get_put hc _))
  by_cases ha : a.party ∈ C
  · obtain ⟨γ, hγ, gh⟩ := far.ghost hc ha
    have wait := @take_wait _ _ (Bad.of F) _ _ _ _ hy
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gh.same (.inl wait)
    rw [if_pos ha, static_next, @reply_ghost _ _ _ _ (Bad.of C) _ _ _ _ _ hγ, @answer_next (Bad.of C)]
    simp only [List.getElem?_concat_length, @take_ghost _ _ _ (Bad.of C) _ _ _ _ g1 g2 g4 g6 (sp.trans hy)]
    refine drive_in (k := 0) (ext := [(Held.fitted γ r (spoil C F a s.tags r p)).took r]) S (far.cut.put_in (b := a.took r) hc ha ha) far.spent (homes.put home) inv
      (get_put hc _) ha veilS_idem hv (far.fast.put hc rfl free) free ?_ rfl ⟨⟨g1, congrArg (fun d : Transcript G => (⟨d.task, r :: d.past⟩ : Transcript G)) g2, g3⟩,
        ⟨rfl, gh.once wait, rfl, g5.trans (gh.once wait)⟩, ?_⟩ fun f a₂ γ₂ _ gh => ?_
    · simp [State.put]
    · refine Eq.trans ?_ g6
      simp only [OnlineRun.took, Held.fitted]
      cases γ.log <;> rfl
    · rw [filter_put (b := a.took r) hc ha ha, num_put.2, List.set_set]
      exact forall₂_set far.ghosts _ gh
  · rw [if_neg ha, static_next, @reply_run _ _ _ (Bad.of C), @answer_next (Bad.of C), far.cut.at hc ha]
    simp only [sp, hy, onK_map, PMF.map_comp]
    have := drive_out (p := q) (w' := w') S (far.put_out (b := a.took r) hc ha rfl free) (homes.put home) inv (get_put hc _) ha veilS_idem hv free
    rw [num_put.1] at this
    exact this
end MoulinHelped.Adaptive.Wrap
