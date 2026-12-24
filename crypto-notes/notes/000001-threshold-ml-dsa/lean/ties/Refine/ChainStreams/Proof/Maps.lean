import Refine.ChainStreams.Properties
/-! # Maps as lists with rising keys -/
namespace Refine.ChainStreams.Spec
variable {K V : Type} [LinearOrder K]

@[simp] theorem look_nil (k : K) : look ([] : List (K × V)) k = none := rfl
theorem look_cons (x : K × V) (m : List (K × V)) (k : K) : look (x :: m) k = if x.1 = k then some x.2 else look m k := by
  by_cases e : x.1 = k <;> simp [look, e]
theorem look_append (a b : List (K × V)) (k : K) : look (a ++ b) k = (look a k).or (look b k) := by
  simp only [look, List.find?_append, Option.map_or]
theorem look_filter (q : K → Bool) (m : List (K × V)) (k : K) :
    look (m.filter fun x => q x.1) k = if q k then look m k else none := by
  induction m with
  | nil => simp
  | cons x m ih =>
    by_cases hq : q x.1
    · rw [List.filter_cons_of_pos (by simpa using hq), look_cons, look_cons, ih]
      by_cases e : x.1 = k
      · subst e; simp [hq]
      · simp [e]
    · rw [List.filter_cons_of_neg (by simpa using hq), look_cons, ih]
      by_cases e : x.1 = k
      · subst e; simp [hq]
      · simp [e]
theorem look_eq_none {m : List (K × V)} {k : K} : look m k = none ↔ ∀ x ∈ m, x.1 ≠ k := by
  simp [look]
theorem mem_of_look {m : List (K × V)} {k : K} {v : V} (h : look m k = some v) : (k, v) ∈ m := by
  simp only [look, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have h1 : x.1 = k := by simpa using List.find?_some hx
  exact h1 ▸ List.mem_of_find?_eq_some hx
theorem Rises.tail {x : K × V} {m : List (K × V)} (h : Rises (x :: m)) : Rises m := (List.pairwise_cons.1 h).2
theorem Rises.head {x : K × V} {m : List (K × V)} (h : Rises (x :: m)) : ∀ y ∈ m, x.1 < y.1 := (List.pairwise_cons.1 h).1
theorem look_of_mem {m : List (K × V)} (hm : Rises m) {k : K} {v : V} (h : (k, v) ∈ m) : look m k = some v := by
  induction m with
  | nil => simp at h
  | cons x m ih =>
    rw [look_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := hm.head _ h
      rw [if_neg (ne_of_lt this), ih hm.tail h]
theorem look_put (m : List (K × V)) (k j : K) (v : V) : look (put m k v) j = if j = k then some v else look m j := by
  have a := look_filter (fun y => decide (y < k)) m j
  have b := look_filter (fun y => decide (k < y)) m j
  rw [put, look_append, look_cons, a, b]
  rcases lt_trichotomy j k with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_gt h, ne_of_gt h]
  · subst h; simp
  · simp [h, ne_of_gt h, not_lt_of_gt h, ne_of_lt h]
theorem look_erase (m : List (K × V)) (k j : K) : look (erase m k) j = if j = k then none else look m j := by
  have a := look_filter (fun y => decide (y ≠ k)) m j
  rw [erase, a]; by_cases e : j = k <;> simp [e]
theorem mem_put {m : List (K × V)} {k : K} {v : V} {x : K × V} : x ∈ put m k v ↔ x = (k, v) ∨ (x ∈ m ∧ x.1 ≠ k) := by
  simp only [put, List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  constructor
  · rintro (⟨h, h'⟩ | h | ⟨h, h'⟩)
    exacts [.inr ⟨h, ne_of_lt h'⟩, .inl h, .inr ⟨h, ne_of_gt h'⟩]
  · rintro (h | ⟨h, h'⟩)
    · exact .inr (.inl h)
    · rcases lt_or_gt_of_ne h' with c | c
      exacts [.inl ⟨h, c⟩, .inr (.inr ⟨h, c⟩)]
theorem mem_erase {m : List (K × V)} {k : K} {x : K × V} : x ∈ erase m k ↔ x ∈ m ∧ x.1 ≠ k := by simp [erase]
theorem Rises.filter {m : List (K × V)} (h : Rises m) (q : K × V → Bool) : Rises (m.filter q) := List.Pairwise.filter _ h
theorem Rises.erase {m : List (K × V)} (h : Rises m) (k : K) : Rises (erase m k) := h.filter _
theorem Rises.put {m : List (K × V)} (h : Rises m) (k : K) (v : V) : Rises (put m k v) := by
  unfold Rises Spec.put
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨List.Pairwise.filter _ h, ⟨fun a ha => by simpa using (List.mem_filter.1 ha).2, List.Pairwise.filter _ h⟩, ?_⟩
  intro a ha b hb
  have ha' : a.1 < k := by simpa using (List.mem_filter.1 ha).2
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha'
  · exact lt_trans ha' (by simpa using (List.mem_filter.1 hb).2)
theorem Rises.map {W : Type} {m : List (K × V)} (h : Rises m) (g : K × V → W) : Rises (m.map fun x => (x.1, g x)) := by
  unfold Rises; rw [List.pairwise_map]; exact h
theorem look_map {W : Type} (m : List (K × V)) (g : K → V → W) (k : K) :
    look (m.map fun x => (x.1, g x.1 x.2)) k = (look m k).map (g k) := by
  induction m with
  | nil => rfl
  | cons x m ih => rw [List.map_cons, look_cons, look_cons, ih]; by_cases e : x.1 = k <;> simp [e]

/-- A list with rising keys is its part below k, its entry at k and its part above. -/
theorem split_at {a b : List (K × V)} {k : K} {v : V} (h : Rises (a ++ (k, v) :: b)) :
    (a ++ (k, v) :: b).filter (·.1 < k) = a ∧ (a ++ (k, v) :: b).filter (k < ·.1) = b := by
  have h1 := List.pairwise_append.1 h
  have lo : ∀ x ∈ a, x.1 < k := fun x hx => h1.2.2 x hx (k, v) (by simp)
  have hi : ∀ x ∈ b, k < x.1 := Rises.head h1.2.1
  constructor
  · rw [List.filter_append, List.filter_eq_self.2 (by simpa using fun x y h => lo (x, y) h), List.filter_cons_of_neg (by simp),
      List.filter_eq_nil_iff.2 (by simpa using fun x y h => le_of_lt (hi (x, y) h)), List.append_nil]
  · rw [List.filter_append, List.filter_eq_nil_iff.2 (by simpa using fun x y h => le_of_lt (lo (x, y) h)),
      List.filter_cons_of_neg (by simp), List.filter_eq_self.2 (by simpa using fun x y h => hi (x, y) h), List.nil_append]
theorem put_mid {a b : List (K × V)} {k : K} {v : V} (h : Rises (a ++ (k, v) :: b)) (w : V) :
    put (a ++ (k, v) :: b) k w = a ++ (k, w) :: b := by rw [put, (split_at h).1, (split_at h).2]
theorem look_mid {a b : List (K × V)} {k : K} {v : V} (h : Rises (a ++ (k, v) :: b)) : look (a ++ (k, v) :: b) k = some v :=
  look_of_mem h (by simp)
theorem erase_eq {m : List (K × V)} (h : Rises m) (k : K) : erase m k = m.filter (·.1 < k) ++ m.filter (k < ·.1) := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    have ih := ih h.tail
    unfold Spec.erase at ih ⊢
    rcases lt_trichotomy x.1 k with c | c | c
    · simp [c, ne_of_lt c, not_lt_of_gt c, ← ih]
    · have : m.filter (·.1 < k) = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using le_of_lt (c ▸ h.head y hy)
      simp only [this, List.nil_append] at ih
      simp [c, this, ← ih]
    · have : m.filter (·.1 < k) = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using le_of_lt (lt_trans c (h.head y hy))
      simp only [this, List.nil_append] at ih
      simp [c, ne_of_gt c, not_lt_of_gt c, this, ← ih]
theorem erase_mid {a b : List (K × V)} {k : K} {v : V} (h : Rises (a ++ (k, v) :: b)) : erase (a ++ (k, v) :: b) k = a ++ b := by
  rw [erase_eq h, (split_at h).1, (split_at h).2]
theorem put_erase (m : List (K × V)) (k : K) (v : V) : put (erase m k) k v = put m k v := by
  simp only [put, Spec.erase, List.filter_filter]
  congr 1
  · exact List.filter_congr fun x _ => by by_cases c : x.1 < k <;> simp [c, ne_of_lt]
  · congr 1; exact List.filter_congr fun x _ => by by_cases c : k < x.1 <;> simp [c, ne_of_gt]
theorem put_put (m : List (K × V)) (k : K) (v w : V) : put (put m k v) k w = put m k w := by
  simp only [put, List.filter_append, List.filter_filter, List.filter_cons, lt_self_iff_false, decide_false]
  have a : m.filter (fun x => decide (x.1 < k) && decide (k < x.1)) = [] :=
    List.filter_eq_nil_iff.2 fun x _ => by simpa using fun h => le_of_lt h
  have b : m.filter (fun x => decide (k < x.1) && decide (x.1 < k)) = [] :=
    List.filter_eq_nil_iff.2 fun x _ => by simpa using fun h => le_of_lt h
  simp [a, b]
theorem erase_of_none {m : List (K × V)} {k : K} (h : look m k = none) : erase m k = m :=
  List.filter_eq_self.2 fun x hx => by simpa using look_eq_none.1 h x hx
theorem exists_mid {m : List (K × V)} {k : K} {v : V} (h : look m k = some v) : ∃ a b, m = a ++ (k, v) :: b :=
  List.append_of_mem (mem_of_look h)
theorem put_same {m : List (K × V)} (hm : Rises m) {k : K} {v : V} (h : look m k = some v) : put m k v = m := by
  obtain ⟨a, b, rfl⟩ := exists_mid h; exact put_mid hm v
theorem put_last {m : List (K × V)} {k : K} (h : ∀ x ∈ m, x.1 < k) (v : V) : put m k v = m ++ [(k, v)] := by
  rw [put, List.filter_eq_self.2 (by simpa using fun x y c => h (x, y) c),
    List.filter_eq_nil_iff.2 (by simpa using fun x y c => le_of_lt (h (x, y) c))]
theorem length_put_le {m : List (K × V)} (hm : Rises m) (k : K) (v : V) : (put m k v).length ≤ m.length + 1 := by
  have := congrArg List.length (erase_eq hm k)
  have h2 : (erase m k).length ≤ m.length := List.length_filter_le ..
  simp only [put, List.length_append, List.length_cons] at this ⊢; omega
theorem keys_put {m : List (K × V)} (hm : Rises m) {k : K} {v : V} (h : look m k = some v) (w : V) :
    (put m k w).map (·.1) = m.map (·.1) := by
  obtain ⟨a, b, rfl⟩ := exists_mid h; rw [put_mid hm]; simp
/-- To erase each key of a list is to keep the entries whose keys it lacks. -/
theorem foldl_erase (m : List (K × V)) (gone : List K) : gone.foldl erase m = m.filter (·.1 ∉ gone) := by
  induction gone generalizing m with
  | nil => simp
  | cons k gone ih =>
    rw [List.foldl_cons, ih, Spec.erase, List.filter_filter]
    exact List.filter_congr fun x _ => by by_cases c : x.1 = k <;> simp [c]
/-- To erase the keys of the entries that fail a test is to keep those that pass. -/
theorem erase_failing {m : List (K × V)} (hm : Rises m) (q : K × V → Bool) :
    ((m.filter fun x => !q x).map (·.1)).foldl erase m = m.filter q := by
  rw [foldl_erase]
  refine List.filter_congr fun x hx => ?_
  by_cases c : q x
  · simp only [c, decide_eq_true_eq, List.mem_map, List.mem_filter, not_exists, not_and]
    rintro y ⟨hy, hq⟩ e
    have h1 := look_of_mem hm (k := y.1) (v := y.2) hy
    have h2 := look_of_mem hm (k := x.1) (v := x.2) hx
    have : y = x := Prod.ext e (by rw [e, h2] at h1; exact (Option.some.inj h1).symm)
    simp [this, c] at hq
  · simp only [c, decide_eq_false_iff_not, not_not, List.mem_map, List.mem_filter]
    exact ⟨x, ⟨hx, by simpa using c⟩, rfl⟩

end Refine.ChainStreams.Spec
