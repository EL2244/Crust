import RobustTools.Proof.VeilsSpan

/-! # Simulated answers lie on one polynomial -/
noncomputable section
namespace RobustTables.Blame.Answer
open Finset Function Classical Common
open RobustTools RobustTools.Proof
variable {H : Type} [Fintype H] {f : ℕ} {G : Veiling H f}

/-- The answers lie on one polynomial with the points on the corrupt holders, which is zero at an honest prover. -/
def OnLine (G : Veiling H f) (said : H → Option G.Vals) (j : H) (y : H → G.Vals) : Prop := ∀ c, ∃ w : H → G.K c,
  Lies (G.pts c) Set.univ f w ∧ (∀ l ∈ G.corrupt, w l = y l c) ∧ (j ∉ G.corrupt → w j = 0) ∧ ∀ l v, said l = some v → l ∉ G.corrupt ∧ w l = v c
omit [Fintype H] in
/-- Before the first answer. -/
theorem onLine_none (hC : #G.corrupt ≤ f) {said : H → Option G.Vals} (h : ∀ l, said l = none) (j : H) (y : H → G.Vals) : OnLine G said j y := fun c => by
  obtain ⟨w, k, e⟩ := Veil.free (π := G.pts c) (E := insert j G.corrupt) (f := f) ((card_insert_le ..).trans (by omega))
    fun l => if l ∈ G.corrupt then y l c else 0
  exact ⟨w, k, fun l hl => (e l (mem_insert_of_mem hl)).trans (if_pos hl), fun hj => (e j (mem_insert_self ..)).trans (if_neg hj),
    fun l v a => by simp [h l] at a⟩
omit [Fintype H] in
theorem said_note' (s : G.Said) (j g l m j' g') : s.note j g l m j' g' = if j' = j ∧ g' = g then update (s j g) l (some m) else s j' g' := by
  by_cases a : j' = j
  · subst a
    by_cases b : g' = g <;> simp [Veiling.Said.note, b]
  · simp [Veiling.Said.note, a]
theorem next_some {s : G.Said} {j g l v} (h : s j g l = some v) (y u) : s.next j g l y u = v := by
  simp only [Veiling.Said.next, h, Option.getD_some]
/-- One more answer. -/
theorem onLine_next {s : G.Said} {j : H} {g : G.Label} {l : H} {y : H → G.Vals} (hl : l ∉ G.corrupt) (h : OnLine G (s j g) j y) (u : G.Vals) :
    OnLine G (update (s j g) l (some (s.next j g l (fun l' => y l') u))) j y := fun c => by
  obtain ⟨w, k, onC, atj, said⟩ := h c
  have keep {w' : H → G.K c} (k' : Lies (G.pts c) Set.univ f w') (same : ∀ l', l' ∈ insert j G.corrupt ∨ s j g l' ≠ none → l' ≠ l ∨ l' = j → w' l' = w l')
      (new : w' l = s.next j g l (fun l' => y l') u c) : ∃ w : H → G.K c, Lies (G.pts c) Set.univ f w ∧ (∀ l ∈ G.corrupt, w l = y l c) ∧
        (j ∉ G.corrupt → w j = 0) ∧ ∀ l' v, update (s j g) l (some (s.next j g l (fun l' => y l') u)) l' = some v → l' ∉ G.corrupt ∧ w l' = v c := by
    refine ⟨w', k', fun i hi => (same i (.inl (mem_insert_of_mem hi)) (.inl fun e => hl (e ▸ hi))).trans (onC i hi),
      fun hj => (same j (.inl (mem_insert_self ..)) (.inr rfl)).trans (atj hj), fun i v e => ?_⟩
    by_cases a : i = l
    · subst a; rw [update_self] at e; exact ⟨hl, Option.some.inj e ▸ new⟩
    · rw [update_of_ne a] at e
      exact ⟨(said i v e).1, (same i (.inr (by simp [e])) (.inl a)).trans (said i v e).2⟩
  rcases e : s j g l with _ | v
  swap
  · exact keep k (fun _ _ _ => rfl) (by rw [next_some e]; exact (said l v e).2)
  by_cases a : l = j
  · exact keep k (fun _ _ _ => rfl) (by simp only [Veiling.Said.next, e, Option.getD_none, if_pos a]; exact a ▸ atj (a ▸ hl))
  let E : Finset H := {l' ∉ insert j G.corrupt | s j g l' ≠ none}
  have mem {i} (h : i ∈ insert j G.corrupt ∨ s j g i ≠ none) : i ∈ insert j G.corrupt ∪ E := by
    by_cases b : i ∈ insert j G.corrupt
    exacts [mem_union_left _ b, mem_union_right _ (mem_filter.2 ⟨mem_compl.2 b, h.resolve_left b⟩)]
  by_cases b : #E + #(insert j G.corrupt) ≤ f
  · obtain ⟨w', k', e'⟩ := Veil.free (π := G.pts c) (E := insert l (insert j G.corrupt ∪ E)) (f := f)
      ((card_insert_le ..).trans (by have := card_union_le (insert j G.corrupt) E; omega)) (update w l (u c))
    refine keep k' (fun i hi n => ?_) ?_
    · rw [e' i (mem_insert_of_mem (mem hi)), update_of_ne (n.elim id fun x y => a (y ▸ x))]
    · rw [e' l (mem_insert_self ..), update_self]
      simp only [Veiling.Said.next, e, Option.getD_none, if_neg a]
      rw [if_pos b]
  · refine keep k (fun _ _ _ => rfl) ?_
    simp only [Veiling.Said.next, e, Option.getD_none, if_neg a]
    rw [if_neg b]
    refine Veil.eq_lagrange k (Set.subset_univ _) ?_ (fun i hi => ?_) trivial
    · rw [card_union_of_disjoint (disjoint_right.2 fun l hl => mem_compl.1 (mem_filter.1 hl).1)]
      exact lt_of_lt_of_eq (not_le.1 b) (add_comm ..)
    · split_ifs with x z
      · exact (onC i x).symm
      · exact (z ▸ atj (z ▸ x)).symm
      · obtain ⟨m, e'⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 ((mem_union.1 hi).resolve_left (by simp [x, z]))).2
        rw [e', Option.getD_some, (said i m e').2]
variable {s : G.Said} {j : H} {g : G.Label} {l : H}
theorem onLine_note {y : H → G.Vals} (hl : l ∉ G.corrupt) (h : OnLine G (s j g) j y) (u : G.Vals) :
    OnLine G (s.note j g l (s.next j g l (fun l' => y l') u) j g) j y := by
  rw [said_note', if_pos ⟨rfl, rfl⟩]; exact onLine_next hl h u
omit [Fintype H] in
theorem note_self (m) : s.note j g l m j g l = some m := by rw [said_note', if_pos ⟨rfl, rfl⟩, update_self]
omit [Fintype H] in
theorem note_other (m) {j' g'} (h : ¬ (j' = j ∧ g' = g)) : s.note j g l m j' g' = s j' g' := by rw [said_note', if_neg h]
/-- An answer stays. -/
theorem note_keeps (y u) {j' g' i x} (e : s j' g' i = some x) : s.note j g l (s.next j g l y u) j' g' i = some x := by
  rw [said_note']
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    by_cases d : i = l
    · subst d; rw [update_self, next_some e]
    · rwa [update_of_ne d]
  · exact e

end RobustTables.Blame.Answer
