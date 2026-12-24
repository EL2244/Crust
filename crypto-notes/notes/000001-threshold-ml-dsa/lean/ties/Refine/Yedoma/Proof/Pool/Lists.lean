import Refine.Yedoma.Statement.Pool
/-! # Lists from which items are taken out by a swap -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List
variable {α : Type}

theorem swapOut_perm (l : List α) (i : ℕ) (h : i < l.length) : swapOut l i ~ l.eraseIdx i := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l z _ =>
    simp only [swapOut, getLast?_append, getLast?_singleton, Option.some_or, Option.elim_some]
    simp only [length_append, length_singleton] at h
    rcases Nat.lt_or_ge i l.length with hi | hi
    · rw [set_append_left _ _ hi, dropLast_concat, eraseIdx_append_of_lt_length hi]
      rw [set_eq_take_append_cons_drop, if_pos hi, eraseIdx_eq_take_drop_succ]
      simp only [append_assoc]
      exact Perm.append_left _ (perm_append_singleton z _).symm
    · obtain rfl : i = l.length := by omega
      rw [set_append_right _ _ le_rfl, eraseIdx_append_of_length_le le_rfl]
      simp

theorem swapOut_cons_perm {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) : x :: swapOut l i ~ l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ((swapOut_perm l i hi).cons _).trans (getElem_cons_eraseIdx_perm hi)

theorem swapOut_length {l : List α} {i : ℕ} (h : i < l.length) : (swapOut l i).length = l.length - 1 := by
  rw [(swapOut_perm l i h).length_eq, length_eraseIdx_of_lt h]

theorem swapOut_take {l : List α} {i : ℕ} (h : i < l.length) : (swapOut l i).take i = l.take i := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  simp only [swapOut, getLast?_eq_some_getLast hne, Option.elim_some, dropLast_eq_take, length_set, take_take]
  rw [min_eq_left (by omega), take_set_of_le le_rfl]

theorem thin_perm (p : α → Prop) : ∀ (k i : ℕ) (l : List α), l.length ≤ i + k → (∀ x ∈ l.take i, ¬ p x) →
    (thin p k i l).1 ~ l.filter (¬ p ·) ∧ (thin p k i l).2 ~ l.filter (p ·) := by
  have done : ∀ (i : ℕ) (l : List α), l.length ≤ i → (∀ x ∈ l.take i, ¬ p x) → l ~ l.filter (¬ p ·) ∧ [] ~ l.filter (p ·) := by
    intro i l h hp
    rw [take_of_length_le h] at hp
    rw [filter_eq_self.2 (by simpa using hp), filter_eq_nil_iff.2 (by simpa using hp)]
    exact ⟨.refl _, .refl _⟩
  intro k
  induction k with
  | zero => exact fun i l h hp => done i l h hp
  | succ k ih =>
    intro i l h hp
    simp only [thin]
    cases e : l[i]? with
    | none => exact done i l (by simpa using e) hp
    | some x =>
      have hi := (List.getElem?_eq_some_iff.1 e).1
      have perm := swapOut_cons_perm e
      simp only [Option.elim_some]
      split
      · rename_i hx
        obtain ⟨a, b⟩ := ih i (swapOut l i) (by rw [swapOut_length hi]; omega) (by rwa [swapOut_take hi])
        refine ⟨a.trans ?_, (b.cons x).trans ?_⟩
        · simpa [hx] using perm.filter (¬ p ·)
        · simpa [hx] using perm.filter (p ·)
      · rename_i hx
        refine ih (i + 1) l (by omega) fun y hy => ?_
        rw [take_add_one, e, mem_append] at hy
        rcases hy with hy | hy
        · exact hp y hy
        · simp at hy; rwa [hy]

theorem left_perm (p : α → Prop) (l : List α) : (without p l).1 ~ l.filter (¬ p ·) := (thin_perm p _ 0 l (by simp) (by simp)).1
theorem gone_perm (p : α → Prop) (l : List α) : (without p l).2 ~ l.filter (p ·) := (thin_perm p _ 0 l (by simp) (by simp)).2
@[simp] theorem mem_left {p : α → Prop} {l : List α} {x : α} : x ∈ (without p l).1 ↔ x ∈ l ∧ ¬ p x := by
  simp [(left_perm p l).mem_iff]
@[simp] theorem mem_gone {p : α → Prop} {l : List α} {x : α} : x ∈ (without p l).2 ↔ x ∈ l ∧ p x := by
  simp [(gone_perm p l).mem_iff]
theorem left_length (p : α → Prop) (l : List α) : (without p l).1.length ≤ l.length :=
  (left_perm p l).length_eq.trans_le (length_filter_le ..)
theorem left_nodup {β : Type} {f : α → β} (p : α → Prop) {l : List α} (h : (l.map f).Nodup) : ((without p l).1.map f).Nodup :=
  ((left_perm p l).map f).nodup_iff.2 (h.sublist (filter_sublist.map f))

theorem lastWith_some {p : α → Prop} {l : List α} {i : ℕ} (h : lastWith p l = some i) : ∃ x, l[i]? = some x ∧ p x := by
  have := List.mem_of_getLast? h
  simpa using (mem_filter.1 this).2
theorem lastWith_none {p : α → Prop} {l : List α} : lastWith p l = none ↔ ∀ x ∈ l, ¬ p x := by
  simp only [lastWith, getLast?_eq_none_iff, filter_eq_nil_iff, mem_range]
  constructor
  · intro h x hx hp
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    exact h i hi (by simpa [hi] using hp)
  · intro h i hi
    simpa [hi] using h _ (getElem_mem hi)
theorem lastWith_of_mem {p : α → Prop} {l : List α} {x : α} (hx : x ∈ l) (hp : p x) : ∃ i, lastWith p l = some i :=
  Option.ne_none_iff_exists'.1 fun h => lastWith_none.1 h x hx hp

/-- Items of a list whose names differ are equal if their names are. -/
theorem same_of_name {β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) :
    x = y := inj_on_of_nodup_map h hx hy e
theorem mem_swapOut {β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {i : ℕ} {x y : α} (e : l[i]? = some x) :
    y ∈ swapOut l i ↔ y ∈ l ∧ f y ≠ f x := by
  have perm := swapOut_cons_perm e
  have nd := (perm.map f).nodup_iff.2 h
  simp only [map_cons, nodup_cons, mem_map, not_exists, not_and] at nd
  rw [← perm.mem_iff, mem_cons]
  exact ⟨fun hy => ⟨.inr hy, nd.1 y hy⟩, fun ⟨hy, ne⟩ => hy.resolve_left fun c => ne (c ▸ rfl)⟩
theorem swapOut_nodup {β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {i : ℕ} {x : α} (e : l[i]? = some x) :
    ((swapOut l i).map f).Nodup := (nodup_cons.1 (((swapOut_cons_perm e).map f).nodup_iff.2 h)).2

open Pool
@[simp] theorem release_names (p : State → Prop) (l : List (Held α)) : (release p l).map (·.name) = l.map (·.name) := by
  simp only [release, map_map]; exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> rfl
@[simp] theorem release_length (p : State → Prop) (l : List (Held α)) : (release p l).length = l.length := by simp [release]
theorem mem_release {p : State → Prop} {l : List (Held α)} {y : Held α} :
    y ∈ release p l ↔ ∃ x ∈ l, y = { x with state := if p x.state then .free else x.state } := by
  simp only [release, mem_map]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  split <;> exact eq_comm
@[simp] theorem mark_names (l : List (Held α)) (i : ℕ) (s : State) : (mark l i s).map (·.name) = l.map (·.name) := by
  refine List.ext_getElem? fun j => ?_
  simp only [mark, getElem?_map, getElem?_modify]
  cases l[j]? <;> simp; split <;> rfl
@[simp] theorem mark_length (l : List (Held α)) (i : ℕ) (s : State) : (mark l i s).length = l.length := by simp [mark]
/-- With names that differ, mark sets the state of the item with one name. -/
theorem mark_eq {l : List (Held α)} (h : (l.map (·.name)).Nodup) {i : ℕ} {x : Held α} (e : l[i]? = some x) (s : State) :
    mark l i s = l.map fun y => if y.name = x.name then { y with state := s } else y := by
  refine List.ext_getElem? fun j => ?_
  simp only [mark, getElem?_map, getElem?_modify]
  cases f : l[j]? with
  | none => simp
  | some y =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 f
    have : l[j].name = l[i].name ↔ i = j := by
      refine ⟨fun c => ?_, fun c => by subst c; rfl⟩
      have := (List.nodup_iff_injective_getElem.1 h) (a₁ := ⟨j, by simpa⟩) (a₂ := ⟨i, by simpa⟩) (by simpa using c)
      exact (Fin.mk.inj this).symm
    simp [this]
theorem mark_none {l : List (Held α)} {i : ℕ} (e : l[i]? = none) (s : State) : mark l i s = l :=
  List.modify_eq_self (by simpa using e)
theorem find_some {l : List (Held α)} {y : Name} {i : ℕ} (h : find l y = some i) : ∃ x, l[i]? = some x ∧ x.name = y := lastWith_some h
theorem find_none {l : List (Held α)} {y : Name} : find l y = none ↔ ∀ x ∈ l, x.name ≠ y := lastWith_none
end Refine.Yedoma.Proof
