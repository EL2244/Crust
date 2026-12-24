import Aggregate.Outer.Statement.Entries

namespace Refine.Aggregate.Codes

open Aggregate.Iop.Entries

def Rising (l : List ℕ) : Prop := ∀ i, 1 ≤ i → i < l.length → l.getD (i - 1) 0 < l.getD i 0

def Under (all : List ℕ) (p index : ℕ) : Prop := ∀ j < p, j < all.length → all.getD j 0 < index

def Reached (all : List ℕ) (p index : ℕ) : Option ℕ → Prop
  | some a => p ≤ a ∧ a < all.length ∧ index ≤ all.getD a 0 ∧ ∀ j, p ≤ j → j < a → all.getD j 0 < index
  | none => ∀ j, p ≤ j → j < all.length → all.getD j 0 < index

def placesOf (all wanted : List ℕ) : Option (List ℕ) :=
  if ∀ w ∈ wanted, w ∈ all then some (wanted.map fun w => all.idxOf w) else none

theorem pairwise_getD {l : List ℕ} (h : l.Pairwise (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l.getD i 0 < l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
  exact List.pairwise_iff_getElem.mp h i j _ hj hij

theorem rising_iff (l : List ℕ) : Rising l ↔ l.Pairwise (· < ·) := by
  constructor
  · intro h
    have key : ∀ d i, i + d + 1 < l.length → l.getD i 0 < l.getD (i + d + 1) 0 := by
      intro d
      induction d with
      | zero => intro i hi; simpa using h (i + 1) (by omega) hi
      | succ d ih =>
        intro i hi
        have := h (i + (d + 1) + 1) (by omega) hi
        exact (ih i (by omega)).trans this
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have := key d i hj
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
  · intro h i h1 hi
    exact pairwise_getD h (by omega) hi

theorem last_lt_iff {l : List ℕ} {n : ℕ} (h : l.Pairwise (· < ·)) (hl : l ≠ []) :
    l.getD (l.length - 1) 0 < n ↔ ∀ x ∈ l, x < n := by
  have hp := List.length_pos_iff.mpr hl
  constructor
  · intro c x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [← List.getD_eq_getElem _ 0 hi]
    by_cases e : i = l.length - 1
    · rwa [e]
    · exact (pairwise_getD h (by omega) (by omega)).trans c
  · intro c
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact c _ (List.getElem_mem _)

theorem under_zero (all : List ℕ) (index : ℕ) : Under all 0 index := fun _ h => by omega

theorem under_succ {all : List ℕ} (h : all.Pairwise (· < ·)) {mid index : ℕ} (hm : mid < all.length)
    (hs : all.getD mid 0 < index) : Under all (mid + 1) index := by
  intro j hj _
  by_cases e : j = mid
  · rwa [e]
  · exact (pairwise_getD h (by omega) hm).trans hs

theorem Reached.none_not_mem {all : List ℕ} {p index : ℕ} (hu : Under all p index)
    (h : Reached all p index none) : index ∉ all := by
  intro hx
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have a : all.getD i 0 < index := if c : i < p then hu i c hi else h i (by omega) hi
  rw [List.getD_eq_getElem _ _ hi] at a
  omega

theorem Reached.under {all : List ℕ} {p index a : ℕ} (hu : Under all p index)
    (h : Reached all p index (some a)) : Under all a index :=
  fun j hj hl => if c : j < p then hu j c hl else h.2.2.2 j (by omega) hj

theorem Reached.ne_not_mem {all : List ℕ} (hp : all.Pairwise (· < ·)) {p index a : ℕ}
    (hu : Under all p index) (h : Reached all p index (some a)) (hn : all.getD a 0 ≠ index) : index ∉ all := by
  intro hx
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  rw [← List.getD_eq_getElem _ 0 hi] at e
  have h3 := h.2.2.1
  rcases lt_trichotomy i a with c | c | c
  · have := h.under hu i c hi; omega
  · subst c; exact hn e
  · have := pairwise_getD hp c hi; omega

theorem Reached.hit {all : List ℕ} {p index a : ℕ} (hu : Under all p index)
    (h : Reached all p index (some a)) (he : all.getD a 0 = index) :
    index ∈ all ∧ all.idxOf index = a ∧ ∀ next, index < next → Under all a next := by
  have ha := h.2.1
  have hu' := h.under hu
  rw [List.getD_eq_getElem _ _ ha] at he
  have hm : index ∈ all := he ▸ List.getElem_mem ha
  refine ⟨hm, ?_, fun next hn j hj hl => (hu' j hj hl).trans hn⟩
  have hi := List.idxOf_lt_length_of_mem hm
  have e : all[all.idxOf index] = index := List.getElem_idxOf hi
  apply le_antisymm
  · by_contra c
    have := List.not_of_lt_findIdx (p := (· == index)) (xs := all) (i := a) (by simpa [List.idxOf] using c)
    simp [he] at this
  · by_contra c
    have := hu' (all.idxOf index) (by omega) hi
    rw [List.getD_eq_getElem _ _ hi] at this
    omega

theorem placesOf_none {all wanted : List ℕ} {w : ℕ} (hw : w ∈ wanted) (h : w ∉ all) :
    placesOf all wanted = none := if_neg fun c => h (c w hw)

theorem placesOf_some {all wanted : List ℕ} (h : ∀ w ∈ wanted, w ∈ all) :
    placesOf all wanted = some (wanted.map fun w => all.idxOf w) := if_pos h

theorem placesOf_lt {all wanted ps : List ℕ} (h : placesOf all wanted = some ps) :
    ps.length = wanted.length ∧ ∀ p ∈ ps, p < all.length := by
  unfold placesOf at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  refine ⟨by simp, fun p hp => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  exact List.idxOf_lt_length_of_mem (c w hw)

theorem lookup_idxOf (list : List (ℕ × Bytes)) (w : ℕ) :
    (list.map Prod.snd).getD ((list.map Prod.fst).idxOf w) [] = (list.lookup w).getD [] := by
  induction list with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨a, m⟩ := x
    by_cases c : a = w
    · subst c; simp [List.lookup]
    · have c' : (w == a) = false := by simpa using Ne.symm c
      simp only [List.map_cons, List.lookup, c']
      rw [List.idxOf_cons_ne _ c, List.getD_cons_succ, ih]

theorem pick_picked (list : List (ℕ × Bytes)) {wanted ps : List ℕ}
    (h : placesOf (list.map Prod.fst) wanted = some ps) :
    (ps.map fun p => (list.map Prod.snd).getD p []) = wanted.map fun j => (list.lookup j).getD [] := by
  unfold placesOf at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  rw [List.map_map]
  exact List.map_congr_left fun w _ => lookup_idxOf list w

end Refine.Aggregate.Codes
