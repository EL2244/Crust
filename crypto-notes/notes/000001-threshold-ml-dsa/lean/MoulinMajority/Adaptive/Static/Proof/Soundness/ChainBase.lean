-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.ChainBase`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.Soundness.Same
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

theorem Stop.idxOf?_get {β : Type} [BEq β] [LawfulBEq β] (a : β) (l : List β) (n : ℕ) (h : l.idxOf? a = some n) :
    l[n]? = some a := by
  induction l generalizing n with
  | nil => simp [List.idxOf?] at h
  | cons x l ih =>
    by_cases hx : x = a
    · subst hx
      simp [List.idxOf?, List.findIdx?_cons] at h
      subst h
      simp
    · simp [List.idxOf?, List.findIdx?_cons, hx] at h
      obtain ⟨m, hm, rfl⟩ := h
      simpa using ih m (by simpa [List.idxOf?] using hm)
theorem Stop.walk_append {β : Type} (γ' : List (Broadcast G)) : ∀ (γ : List (Broadcast G)) (p : Program Affine β) (n : Bool → ℕ)
    (seen : List OpenedRelation) (y : β × List OpenedRelation × List (Broadcast G)), walk p n seen γ = some y →
      walk p n seen (γ ++ γ') = some (y.1, y.2.1, y.2.2 ++ γ')
  | [], p, n, seen, y, h => by
    cases p with
    | done b => simp only [walk, Option.some.injEq] at h; subst h; simp [walk]
    | fail => simp [walk] at h
    | step c k => simp [walk] at h
  | r :: γ, p, n, seen, y, h => by
    cases p with
    | done b => simp only [walk, Option.some.injEq] at h; subst h; simp [walk]
    | fail => simp [walk] at h
    | step c k =>
      simp only [walk, List.cons_append] at h ⊢
      exact Stop.walk_append γ' γ _ _ _ y h
theorem Stop.sound_cons {d : Transcript G} (hk : d.task.slots = 0) {y} (hd : (ρ d.task).trace d = some y) (r : Broadcast G) (h : w.Sound ρ d) :
    w.Sound ρ ⟨d.task, r :: d.past⟩ := by
  have h3 : 3 ≤ d.past.length := by
    by_contra h3
    simp [Plan.trace, h3] at hd
  have hne : d.past ≠ [] := by intro e; rw [e] at h3; simp at h3
  have hrid := Stop.rid_cons d r hne
  have hpts : w.points ρ ⟨d.task, r :: d.past⟩ = w.points ρ d := by
    funext b j
    simp only [World.points, World.holds, World.peerRun, hrid]
  have hrep : (⟨d.task, r :: d.past⟩ : Transcript G).reply 3 = d.reply 3 := by
    simp only [Transcript.reply, List.reverse_cons]
    exact List.getD_append _ _ _ _ (by simp; omega)
  have htr : (ρ d.task).trace ⟨d.task, r :: d.past⟩ = some (y.1, y.2.1, y.2.2 ++ [r]) := by
    simp only [Plan.trace] at hd ⊢
    rw [if_pos h3] at hd
    rw [if_pos (by simp; omega), hrep]
    simp only [List.reverse_cons, List.drop_append_of_le_length (by simp; omega : 3 ≤ d.past.reverse.length)]
    exact Stop.walk_append [r] _ _ _ _ y hd
  refine ⟨fun _ hnew => ?_, fun e => absurd hk e⟩
  obtain ⟨hfit, hmet⟩ := h.1 hk hnew
  refine ⟨fun b => by simpa only [hpts] using hfit b, fun y' hy' => ?_⟩
  rw [htr] at hy'
  cases hy'
  simpa only [World.dealt, hpts] using hmet y hd
theorem Stop.table_of_run (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (h1 : w.runs[c]? = some a) (hne : a.transcript.past ≠ []) :
    ∃ I, a.transcript.sid = some I ∧ ∃ k < G.maxRuns, w.ridAt k = some I := by
  obtain ⟨-, hix⟩ := (hw.runs c a h1).mate hne
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 hne)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hix
  simp only [World.index, hI, Option.bind_some] at hk
  have hget := Stop.idxOf?_get I _ k hk
  have hlt : k < w.tables.length := by
    have := (List.getElem?_eq_some_iff.1 hget).1
    simpa using this
  have hc := hw.count
  have h2 : w.runs.countP (fun a => decide (a.transcript.past ≠ [])) ≤ w.runs.length := List.countP_le_length
  refine ⟨I, hI, k, by omega, ?_⟩
  simp only [World.ridAt]
  rw [List.getElem?_map] at hget
  rcases e : w.tables.reverse[k]? with _ | z
  · rw [e] at hget; simp at hget
  · rw [e] at hget; simp only [Option.map_some, Option.some.injEq] at hget ⊢; exact hget
theorem Stop.run_mate (hw : w.Sane ρ) {b : PrepRun G} {I : SessionId G} (hb : b ∈ w.runs) (hr : b.transcript.sid = some I) (d : Transcript G)
    (hd : d.sid = some I) : b.party ∈ d.task.parties ∪ d.task.receivers ∧ b.party ∉ G.corrupt ∧ w.peerRun d b.party = some b := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  have hs : b.transcript.sid.isSome := by rw [hr]; rfl
  have ht : b.transcript.task = d.task := Transcript.t_of_rid hs (hr.trans hd.symm)
  have hk := ((hw.runs c b hc).task).2
  rw [ht] at hk
  exact ⟨(Finset.mem_sdiff.1 hk).1, (Finset.mem_sdiff.1 hk).2, mate_eq hw.toTidy hb rfl hs (hr.trans hd.symm)⟩
end MoulinMajority.Adaptive
