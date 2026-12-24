import KeyMoves.Statement.Symbols

/-! # Lists of members and sizes of committees -/
namespace KeyMoves
open Finset
variable {T : Sorts}

theorem mem_rising {S : Finset ℕ} {j : ℕ} : j ∈ rising S ↔ j ∈ S := by
  simp only [rising, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨(·.2), fun h => ⟨Nat.lt_succ_of_le (le_sup (f := id) h), h⟩⟩
theorem rising_nodup (S : Finset ℕ) : (rising S).Nodup := List.nodup_range.filter _
theorem rising_sorted (S : Finset ℕ) : (rising S).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem rising_toFinset (S : Finset ℕ) : (rising S).toFinset = S := by ext j; simp [mem_rising]
theorem length_rising (S : Finset ℕ) : (rising S).length = #S := by
  rw [← List.toFinset_card_of_nodup (rising_nodup S), rising_toFinset]
theorem least_subset (n : ℕ) (S : Finset ℕ) : least n S ⊆ S := fun _ h => mem_rising.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem card_least {n : ℕ} {S : Finset ℕ} (h : n ≤ #S) : #(least n S) = n := by
  rw [least, List.toFinset_card_of_nodup ((rising_nodup S).sublist (List.take_sublist _ _)), List.length_take, length_rising, min_eq_left h]
theorem lookup_map_pair {X : Type} (l : List ℕ) (x : ℕ → X) (j : ℕ) : (l.map fun i => (i, x i)).lookup j = if j ∈ l then some (x j) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : j = a
    · subst e; simp
    · simp [List.lookup_cons, ih, e, beq_false_of_ne e]
theorem lookup_listed {X : Type} (S : Finset ℕ) (x : ℕ → X) (j : ℕ) : (listed S x).lookup j = if j ∈ S then some (x j) else none := by
  simp only [listed, lookup_map_pair, mem_rising]
theorem mem_listed {X : Type} {S : Finset ℕ} {x : ℕ → X} {y : ℕ × X} : y ∈ listed S x ↔ y.1 ∈ S ∧ y.2 = x y.1 := by
  simp only [listed, List.mem_map, mem_rising]
  exact ⟨by rintro ⟨j, h, rfl⟩; exact ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨y.1, h, Prod.ext rfl e.symm⟩⟩
theorem listed_fst {X : Type} (S : Finset ℕ) (x : ℕ → X) : (listed S x).map Prod.fst = rising S := by simp [listed, Function.comp_def]
theorem sum_rising {G : Type} [AddCommMonoid G] (S : Finset ℕ) (g : ℕ → G) : ((rising S).map g).sum = ∑ j ∈ S, g j := by
  rw [← List.sum_toFinset g (rising_nodup S), rising_toFinset]
theorem Com.two_f (K : Com T) (h : 1 ≤ K.N) : 2 * K.f + 1 ≤ K.threshold := by unfold Com.f Com.threshold; omega
theorem Com.Ok.threshold_eq {D : Design T} {K : Com T} (h : K.Ok D) : K.threshold = K.N - K.f ∧ 1 ≤ K.f := by
  obtain ⟨h1, -, h3, -⟩ := h
  unfold Com.f Com.threshold at *; omega
theorem Com.mem_all_of_line {K : Com T} {j : ℕ} {x} (h : K.line j = some x) : j ∈ K.all := by
  unfold Com.line at h
  split_ifs at h with e
  have : j - 1 < K.lines.length := by
    by_contra n
    simp [List.getElem?_eq_none (not_lt.1 n)] at h
  simp only [Com.all, Com.N, mem_Icc]; omega
theorem Com.card_all (K : Com T) : #K.all = K.N := by simp [Com.all]
theorem index_inj {X Y : Type} {l : List (Option (X × Y))} (h : ((l.filterMap id).map Prod.fst).Nodup) {i j : ℕ} {x y : X × Y}
    (hi : l[i]? = some (some x)) (hj : l[j]? = some (some y)) (e : x.1 = y.1) : i = j := by
  have mem {l : List (Option (X × Y))} {i : ℕ} {x : X × Y} (hi : l[i]? = some (some x)) : x.1 ∈ (l.filterMap id).map Prod.fst :=
    List.mem_map.2 ⟨x, List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hi, rfl⟩, rfl⟩
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    have tail : ((l.filterMap id).map Prod.fst).Nodup := by cases a <;> simp_all
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · obtain rfl : a = some x := by simpa using hi
      exact absurd (e ▸ mem hj) (List.nodup_cons.1 h).1
    · obtain rfl : a = some y := by simpa using hj
      exact absurd (e ▸ mem hi) (List.nodup_cons.1 h).1
    · rw [ih tail hi hj]
/-- A KEM key stands in one line. -/
theorem Com.Ok.line_inj {D : Design T} {K : Com T} (h : K.Ok D) {i j : ℕ} {x y} (hi : K.line i = some x) (hj : K.line j = some y) (e : x.1 = y.1) : i = j := by
  unfold Com.line at hi hj
  split_ifs at hi hj with ei ej
  have := index_inj h.2.2.2.2.1 (Option.join_eq_some_iff.1 hi) (Option.join_eq_some_iff.1 hj) e
  omega
theorem Com.good_line {D : Design T} {K : Com T} {j : ℕ} {x} (h : K.line j = some x) (hj : j ∉ K.bad D) : x.1 = x.2 ∧ D.named x.1 = false := by
  simp only [Com.bad, mem_filter, Com.mem_all_of_line h, h, true_and, Option.mem_def, Option.some.injEq, exists_eq_left', not_or] at hj
  simpa using hj
theorem Com.bad_subset (D : Design T) (K : Com T) : K.bad D ⊆ K.all := filter_subset _ _

end KeyMoves
