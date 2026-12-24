import Coordinator.PhaseCoord
/-! Unique decoding. -/
namespace Threshold.Moulin.Out
open E2E Fields MM Classical
variable {F : Type} [Lean.Grind.Field F] {pt : Place → F} {d need n : Nat} {X H : List Place} {e : Place → List F} {g g' : Nat → F → F}
  {c : F → List F}

theorem count_meet {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter q).length ≤ l.length + (l.filter fun a => p a && q a).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons, List.length_cons]; cases p a <;> cases q a <;> simp <;> omega
theorem tab_ext {α : Type} {u v : Nat → α} : tab n u = tab n v ↔ ∀ t, t < n → u t = v t := by
  simp only [tab, List.map_inj_left, List.mem_range]
/-- Two families that agree on more than d places are equal. -/
theorem family_eq (hH : Distinct pt H) (hl : d < H.length) (hg : ∀ t, IsPoly (d + 1) (g t)) (hg' : ∀ t, IsPoly (d + 1) (g' t))
    (h : ∀ i ∈ H, tab n (g · (pt i)) = tab n (g' · (pt i))) : (fun y => tab n (g · y)) = fun y => tab n (g' · y) :=
  funext fun y => tab_ext.2 fun t ht => (hg t).eq_of_pts (hg' t) hH hl (fun i hi => tab_ext.1 (h i hi) t ht) y
theorem Near.one {need' : Nat} (hX : Distinct pt X) (h : Near pt d need n X e g) (h' : Near pt d need' n X e g') :
    (fun y => tab n (g · y)) = fun y => tab n (g' · y) := by
  have k := count_meet (fun i => decide (e i = tab n (g · (pt i)))) (fun i => decide (e i = tab n (g' · (pt i)))) X
  refine family_eq (hX.filter fun i => decide (e i = tab n (g · (pt i))) && decide (e i = tab n (g' · (pt i))))
    (by have := h.2.1; have := h'.2.1; omega) h.1 h'.1 fun i hi => ?_
  have m := Bool.and_eq_true_iff.1 (List.mem_filter.1 hi).2
  exact (of_decide_eq_true m.1).symm.trans (of_decide_eq_true m.2)
theorem decode_some (h : decode pt d need n X e = some c) : ∃ g, Near pt d need n X e g ∧ c = fun y => tab n (g · y) := by
  unfold decode at h
  split at h
  · next z => exact ⟨_, choose_spec z, (Option.some.inj h).symm⟩
  · cases h
theorem decode_none : decode pt d need n X e = none ↔ ¬ ∃ g, Near pt d need n X e g := by
  unfold decode; split <;> simp [*]
theorem decode_len (h : decode pt d need n X e = some c) (y : F) : (c y).length = n := by
  obtain ⟨g, -, rfl⟩ := decode_some h; simp [tab]
/-- More than d entries are needed, and need of them agree with the result. -/
theorem decode_count (h : decode pt d need n X e = some c) :
    d < X.length ∧ need ≤ (X.filter fun i => e i = c (pt i)).length ∧ X.length + d < 2 * (X.filter fun i => e i = c (pt i)).length := by
  obtain ⟨g, k, rfl⟩ := decode_some h
  have := List.length_filter_le (fun i => decide (e i = tab n (g · (pt i)))) X
  exact ⟨by have := k.2.1; omega, k.2.2, k.2.1⟩
/-- **A family that is near is found.** -/
theorem decode_finds (hX : Distinct pt X) (h : Near pt d need n X e g) : decode pt d need n X e = some fun y => tab n (g · y) := by
  unfold decode
  rw [dif_pos ⟨g, h⟩, Near.one hX (choose_spec (⟨g, h⟩ : ∃ g, Near pt d need n X e g)) h]
/-- **What is decoded is true**, if all entries but those of at most b places are, and need exceeds d + b. -/
theorem decode_true (hX : Distinct pt X) (h : decode pt d need n X e = some c) (hg : ∀ t, IsPoly (d + 1) (g t)) (bad : Place → Bool)
    (hb : d + (X.filter bad).length < need) (ht : ∀ i ∈ X, bad i = false → e i = tab n (g · (pt i))) : c = fun y => tab n (g · y) := by
  obtain ⟨u, k, rfl⟩ := decode_some h
  have a := count_meet (fun i => decide (e i = tab n (u · (pt i)))) (fun i => !bad i) X
  have b : (X.filter bad).length + (X.filter fun i => !bad i).length = X.length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.length_eq_countP_add_countP bad]; simp
  refine family_eq (hX.filter fun i => decide (e i = tab n (u · (pt i))) && !bad i) (by have := k.2.2; omega) k.1 hg fun i hi => ?_
  have m := List.mem_filter.1 hi
  have z := Bool.and_eq_true_iff.1 m.2
  exact (of_decide_eq_true z.1).symm.trans (ht i m.1 (by simpa using z.2))
/-- True entries at the places H give a family that is near. -/
theorem near_of (hH : H.Nodup) (hs : H ⊆ X) (hg : ∀ t, IsPoly (d + 1) (g t)) (ht : ∀ i ∈ H, e i = tab n (g · (pt i)))
    (h1 : X.length + d < 2 * H.length) (h2 : need ≤ H.length) : Near pt d need n X e g := by
  have := hH.length_le_of_subset (l₂ := X.filter fun i => e i = tab n (g · (pt i))) fun i hi => List.mem_filter.2 ⟨hs hi, decide_eq_true (ht i hi)⟩
  exact ⟨hg, by omega, by omega⟩
/-- More than 2f true entries with at most f others are decoded. -/
theorem decode_good {f : Nat} (hX : Distinct pt X) (hg : ∀ t, IsPoly (f + 1) (g t)) (bad : Place → Bool) (hb : (X.filter bad).length ≤ f)
    (ht : ∀ i ∈ X, bad i = false → e i = tab n (g · (pt i))) (hH : H.Nodup) (hs : ∀ i ∈ H, i ∈ X ∧ bad i = false) (hl : 2 * f < H.length) :
    decode pt f (2 * f + 1) n X e = some fun y => tab n (g · y) := by
  have b : (X.filter bad).length + (X.filter fun i => !bad i).length = X.length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.length_eq_countP_add_countP bad]; simp
  have a := hH.length_le_of_subset (l₂ := X.filter fun i => !bad i) fun i hi => List.mem_filter.2 ⟨(hs i hi).1, by rw [(hs i hi).2]; rfl⟩
  exact decode_finds hX (near_of (H := X.filter fun i => !bad i) (hX.nodup.sublist List.filter_sublist) List.filter_sublist.subset hg
    (fun i hi => ht i (List.mem_filter.1 hi).1 (by simpa using (List.mem_filter.1 hi).2)) (by omega) (by omega))
/-- Entries that are all true are decoded. -/
theorem decode_all (hX : Distinct pt X) (hg : ∀ t, IsPoly (d + 1) (g t)) (ht : ∀ i ∈ X, e i = tab n (g · (pt i))) (hl : d < X.length)
    (hn : need ≤ X.length) : decode pt d need n X e = some fun y => tab n (g · y) :=
  decode_finds hX (near_of hX.nodup (fun _ h => h) hg ht (by omega) hn)
theorem eq_tab {l : List F} (h : l.length = n) : l = tab n (l.getD · 0) :=
  List.ext_getElem (by simp [tab, h]) fun i a _ => by simp [tab, List.getD_eq_getElem?_getD, a]
end Threshold.Moulin.Out
