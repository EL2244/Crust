import MoulinMajority.Witness.Controls.RunShowBlindLost
import MoulinMajority.Witness.Controls.RunShowBlindPre
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem avg_le_const {β : Type} (p : PMF β) (F : β → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ y ∈ p.support, F y ≤ c) : avg p F ≤ c :=
  (Hop.avg_le_avg h).trans (Tool.Hyb.avg_const _ _).le

theorem bind_le {β γ : Type} (X : StateT (U1 G3).σ PMF β) (K : β → StateT (U1 G3).σ PMF γ) (s : (U1 G3).σ)
    (F : γ × (U1 G3).σ → ℝ≥0∞) (c : ℝ≥0∞) (hkeep : ∀ y ∈ (X s).support, y.2 = s)
    (hK : ∀ y ∈ (X s).support, avg (K y.1 s) F ≤ c) : avg ((X >>= K) s) F ≤ c := by
  show avg ((X s).bind fun y => K y.1 y.2) F ≤ c
  rw [Tool.Hyb.avg_bind']
  refine avg_le_const _ _ c fun y hy => ?_
  rw [hkeep y hy]; exact hK y hy

theorem preW_set {w : World G3} (hW : PreW w) {c : ℕ} {a : PrepRun G3} (ha : w.runs[c]? = some a) (b : PrepRun G3)
    (hb : b.transcript = a.transcript) (tg : List (Tag G3)) : PreW { w with runs := w.runs.set c b, tags := tg } := by
  obtain ⟨h1, ⟨hnd, hwit⟩, hn, htk⟩ := hW
  obtain ⟨hc, hca⟩ := List.getElem?_eq_some_iff.1 ha
  have haw : a ∈ w.runs := hca ▸ List.getElem_mem hc
  refine ⟨h1, ⟨hnd, fun q hq => ?_⟩, by simpa using hn, fun a' ha' => ?_⟩
  · obtain ⟨a', ha', hp, hr⟩ := hwit q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    by_cases hic : i = c
    · subst hic
      refine ⟨b, ?_, ?_, ?_⟩
      · have h1' := List.getElem_set_self (l := w.runs) (i := i) (a := b) (by simpa using hi)
        have hmem : (w.runs.set i b)[i]'(by simpa using hi) ∈ w.runs.set i b := List.getElem_mem _
        rw [h1'] at hmem
        exact hmem
      · rw [hb, ← hca]; exact hp
      · rw [hb, ← hca]; exact hr
    · refine ⟨w.runs[i], ?_, hp, hr⟩
      have hi' : i < (w.runs.set c b).length := by simpa using hi
      have h2' := List.getElem_set_ne (l := w.runs) (a := b) (Ne.symm hic) hi'
      have hmem : (w.runs.set c b)[i] ∈ w.runs.set c b := List.getElem_mem _
      rw [h2'] at hmem
      exact hmem
  · rcases List.mem_or_eq_of_mem_set ha' with h | h
    · exact htk a' h
    · rw [h, hb]; exact htk a haw

theorem preW_start {w : World G3} (hW : PreW w) (t : Task G3) (ht : t.Ok) (hn : w.runs.length < G3.maxRuns)
    (b : PrepRun G3) (hb : b.transcript = ⟨t, []⟩) (tg : List (Tag G3)) :
    PreW { w with runs := w.runs ++ [b], tags := tg } := by
  obtain ⟨h1, ⟨hnd, hwit⟩, hn', htk⟩ := hW
  refine ⟨h1, ⟨hnd, fun q hq => ?_⟩, ?_, fun a' ha' => ?_⟩
  · obtain ⟨a', ha', hp, hr⟩ := hwit q hq
    exact ⟨a', List.mem_append_left _ ha', hp, hr⟩
  · show (w.runs ++ [b]).length ≤ G3.maxRuns
    rw [List.length_append, List.length_singleton]; omega
  · rcases List.mem_append.1 ha' with h | h
    · exact htk a' h
    · rw [List.mem_singleton] at h; rw [h, hb]; exact ht
theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (q : α × β) (h : q ∈ l) :
    (l.lookup q.1).isSome = true := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : (q.1 == k) = true
    · simp [List.lookup, hk]
    · rw [Bool.not_eq_true] at hk
      simp only [List.lookup, hk]
      rcases List.mem_cons.1 h with h | h
      · subst h; simp at hk
      · exact ih h

theorem rid_cons (t : Task G3) (r : Broadcast G3) (past : List (Broadcast G3)) (hp : past ≠ []) :
    (⟨t, r :: past⟩ : Transcript G3).sid = (⟨t, past⟩ : Transcript G3).sid := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
  simp only [Transcript.sid, List.getLast?_cons_cons]

theorem preW_reply {w : World G3} (hW : PreW w) {c : ℕ} {a : PrepRun G3} (ha : w.runs[c]? = some a) (r : Broadcast G3)
    {I : SessionId G3} (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid = some I) (tabs : List (SessionId G3 × Table G3))
    (htabs : tabs = w.tables ∨ ∃ T', tabs = (I, T') :: w.tables ∧ (w.tables.lookup I).isSome = false)
    (b : PrepRun G3) (hb : b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (tg : List (Tag G3)) :
    PreW { w with tables := tabs, runs := w.runs.set c b, tags := tg } := by
  obtain ⟨h1, ⟨hnd, hwit⟩, hn, htk⟩ := hW
  obtain ⟨hc, hca⟩ := List.getElem?_eq_some_iff.1 ha
  have hbmem : b ∈ w.runs.set c b := by
    have h1' := List.getElem_set_self (l := w.runs) (i := c) (a := b) (by simpa using hc)
    have hmem : (w.runs.set c b)[c]'(by simpa using hc) ∈ w.runs.set c b := List.getElem_mem _
    rw [h1'] at hmem; exact hmem
  have hbp : b.transcript.past ≠ [] := by rw [hb]; simp
  have wit_old : ∀ q ∈ w.tables, ∃ a' ∈ w.runs.set c b, a'.transcript.past ≠ [] ∧ a'.transcript.sid = some q.1 := by
    intro q hq
    obtain ⟨a', ha', hp, hr⟩ := hwit q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    by_cases hic : i = c
    · subst hic
      refine ⟨b, hbmem, hbp, ?_⟩
      rw [hca] at hp hr
      rw [hb, rid_cons _ _ _ hp]
      exact hr
    · refine ⟨w.runs[i], ?_, hp, hr⟩
      have hi' : i < (w.runs.set c b).length := by simpa using hi
      have h2' := List.getElem_set_ne (l := w.runs) (a := b) (Ne.symm hic) hi'
      have hmem : (w.runs.set c b)[i] ∈ w.runs.set c b := List.getElem_mem _
      rw [h2'] at hmem; exact hmem
  refine ⟨h1, ⟨?_, fun q hq => ?_⟩, by simpa using hn, fun a' ha' => ?_⟩
  · rcases htabs with rfl | ⟨T', rfl, hl⟩
    · exact hnd
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hnd⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hmem
      have : (w.tables.lookup I).isSome = true := by
        have hq2 : q.1 = I := hq1
        rw [← hq2]; exact lookup_isSome_of_mem w.tables q hq
      rw [hl] at this; exact Bool.false_ne_true this
  · rcases htabs with rfl | ⟨T', rfl, -⟩
    · exact wit_old q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨b, hbmem, hbp, by rw [hb]; exact hI⟩
      · exact wit_old q hq
  · rcases List.mem_or_eq_of_mem_set ha' with h | h
    · exact htk a' h
    · rw [h, hb]; exact htk a (hca ▸ List.getElem_mem hc)
end MoulinMajority.Ablation.Game
