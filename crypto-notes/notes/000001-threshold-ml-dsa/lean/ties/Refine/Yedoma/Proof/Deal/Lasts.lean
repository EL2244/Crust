import Refine.Yedoma.Statement.Dealt
import Refine.Yedoma.Proof.Basics
/-! # Facts on dealings last -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma
open _root_.seed_engine.program (Wire)
variable {n n' : Net} {D D' D'' : Dealing} {e : Entry}

theorem Entry.Holds.within {w ring r made} (h : e.Holds n w ring r made) (hn : n.Within n') : e.Holds n' w ring r made := by
  obtain ⟨y, hy, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨o, ho, -⟩ := hn.2.2.2.2.1 w y hy
  exact ⟨_, ho, h1, h2, h3, h4, fun m me hme => h5 m me (hn.1 ▸ hme)⟩

theorem Dealt.within (h : Dealt D n) (hn : n.Within n') (hc : n.calls ≤ n'.calls) : Dealt D n' := by
  refine ⟨by rw [hn.1, hn.2.1]; exact h.sets, ⟨h.small.1, h.small.2.1.trans hc, h.small.2.2⟩, fun i hi => ?_, by rw [hn.1]; exact h.bins⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.entries i hi
  exact ⟨hn.1 ▸ h1, hn.1 ▸ h2, h3, fun w hw => (h4 w hw).within hn, h5⟩

theorem Opened.within {late r} (h : Opened D n late r) (hn : n.Within n') : Opened D n' late r := by
  have hl := hn.2.2.2.1
  refine ⟨h.1, fun e he hl' => ?_, fun b hb hl' => ?_⟩
  · have := h.2.1 e he hl'
    split at this
    · exact ⟨this.1, this.2.1, fun w hw => ⟨(this.2.2 w hw).1.within hn, (this.2.2 w hw).2.trans hl⟩⟩
    · refine ⟨this.1, ?_⟩
      have := this.2
      split at this
      · obtain ⟨w, hw, hh⟩ := this
        rw [if_pos ‹_›]; exact ⟨w, hw, hh.within hn⟩
      · rwa [if_neg ‹_›]
  · obtain ⟨h1, h2, h3⟩ := h.2.2 b hb hl'
    refine ⟨h1, h2.trans hl, fun w hw => ?_⟩
    obtain ⟨y, hy, hh⟩ := h3 w hw
    obtain ⟨o, ho, -⟩ := hn.2.2.2.2.1 w y hy
    exact ⟨_, ho, hh⟩

theorem Bound.within {late} (h : Bound D n late) (hn : n.Within n') : Bound D n' late := fun b m c =>
  (h b m c).imp fun t e => hn.2.2.2.2.2.2.2.1 t _ e
theorem Extends.refl (D : Dealing) : Extends D D := ⟨rfl, rfl, le_rfl, fun _ _ => rfl⟩
theorem Extends.trans (a : Extends D D') (b : Extends D' D'') : Extends D D'' := by
  refine ⟨b.1.trans a.1, b.2.1.trans a.2.1, a.2.2.1.trans b.2.2.1, fun i hi => ?_⟩
  rw [b.2.2.2 i (hi.trans_le a.2.2.1), a.2.2.2 i hi]
theorem Extends.count (a : Extends D D') {i} (hi : i < D.entries.length) : D'.entries[i]!.count = D.entries[i]!.count := by
  rw [a.2.2.2 i hi]
theorem Extends.long (a : Extends D D') {i} (hi : i < D.entries.length) : D'.entries[i]!.long = D.entries[i]!.long := by
  rw [a.2.2.2 i hi]
theorem Covers.extends {L} (h : Covers D L) (a : Extends D D') : Covers D' L := by
  refine ⟨a.1 ▸ h.1, a.1 ▸ h.2.1, h.2.2.1, fun w hw => ⟨(h.2.2.2 w hw).1, (h.2.2.2 w hw).2.1, fun x hx => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := (h.2.2.2 w hw).2.2 x hx
  exact ⟨h1.trans_le a.2.2.1, (a.long h1).trans h2, (a.count h1).symm ▸ h3⟩

theorem cover_length (run : ℕ × ℕ) (w : List Lanes) (a : ℕ) : (cover run w a).length ≤ w.length := by
  induction w generalizing a with
  | nil => simp [cover]
  | cons x w ih => have := ih (a + x.2.2); simp only [cover, List.length_append, List.length_cons]; split <;> simp <;> omega
theorem cover_sum (run : ℕ × ℕ) (w : List Lanes) (a : ℕ) :
    ((cover run w a).map (·.2.2)).sum = min (run.1 + run.2) (a + (w.map (·.2.2)).sum) - max run.1 a := by
  induction w generalizing a with
  | nil => simp [cover]
  | cons x w ih => simp only [cover, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]; split <;> simp <;> omega
theorem cover_mem {run : ℕ × ℕ} {w : List Lanes} {a : ℕ} {y} (h : y ∈ cover run w a) :
    ∃ x ∈ w, y.1 = x.1 ∧ y.2.1 + y.2.2 ≤ x.2.1 + x.2.2 := by
  induction w generalizing a with
  | nil => simp [cover] at h
  | cons x w ih =>
    simp only [cover, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨x, by simp, rfl, by simp; omega⟩
      · simp at h
    · obtain ⟨z, hz, h⟩ := ih h
      exact ⟨z, by simp [hz], h⟩

theorem Covers.reorder {L : Lines} {runs : List (ℕ × ℕ)} (h : Covers D L) (h1 : ∀ x ∈ runs, x.1 + x.2 ≤ L.count)
    (h2 : (runs.map (·.2)).sum = L.count) (h3 : ∀ w ∈ L.words, runs.length * w.length < lanes) : Covers D (L.reorder runs) := by
  refine ⟨h.1, by simpa [Lines.reorder] using h.2.1, h.2.2.1, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  obtain ⟨-, hs, hx⟩ := h.2.2.2 w hw
  refine ⟨lt_of_le_of_lt ?_ (h3 w hw), ?_, fun y hy => ?_⟩
  · clear h1 h2 h3 hv
    induction runs with
    | nil => simp
    | cons r runs ih => have := cover_length r w 0; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
  · show _ = L.count
    rw [← h2]
    clear h2 h3 hv
    induction runs with
    | nil => simp
    | cons r runs ih =>
      have := h1 r (by simp)
      simp only [List.flatMap_cons, List.map_append, List.sum_append, cover_sum, hs, List.map_cons, List.sum_cons]
      rw [ih fun x hx => h1 x (by simp [hx])]; omega
  · obtain ⟨r, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨x, hx', e, le⟩ := cover_mem hy
    obtain ⟨a, b, c⟩ := hx x hx'
    rw [e]; exact ⟨a, b, le.trans c⟩
end Refine.Yedoma.Deal

theorem Refine.Yedoma.Proof.dealLasts : Deal.DealLasts :=
  ⟨fun _ _ _ h c => ⟨(·.within h c), fun _ _ o => o.within h⟩, fun _ _ _ a h => h.extends a, fun _ _ _ a b => a.trans b,
    fun _ _ _ h => h.reorder⟩
