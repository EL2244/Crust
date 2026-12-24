/-! # Lists: facts on `getD`, `take`, `drop`, `flatMap` and `replicate` that several components use -/
namespace Sylvanite.Fips202

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_of_ge {α : Type} {l : List α} {i : Nat} (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_append_lt {α : Type} {l m : List α} {i : Nat} (d : α) (h : i < l.length) :
    (l ++ m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} {l m : List α} {i : Nat} (d : α) (h : l.length ≤ i) :
    (l ++ m).getD i d = m.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_flatMap {α β : Type} (g : α → List β) (n : Nat) (hn : 0 < n) (hg : ∀ a, (g a).length = n)
    (d : β) (d' : α) (hd : ∀ j, (g d').getD j d = d) (l : List α) (i : Nat) :
    (l.flatMap g).getD i d = (g (l.getD (i / n) d')).getD (i % n) d := by
  induction l generalizing i with
  | nil => simp only [List.flatMap_nil, List.getD_nil, hd]
  | cons a r ih =>
    rw [List.flatMap_cons]
    by_cases h : i < n
    · rw [getD_append_lt _ (by rw [hg]; exact h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      rfl
    · have h : n ≤ i := by omega
      rw [getD_append_ge _ (by rw [hg]; exact h), hg, ih]
      have e : i / n = (i - n) / n + 1 := by
        rw [Nat.div_eq_sub_div hn h]
      have e2 : i % n = (i - n) % n := Nat.mod_eq_sub_mod h
      rw [e, e2, List.getD_cons_succ]

theorem length_flatMap_const {α β : Type} (g : α → List β) (n : Nat) (hg : ∀ a, (g a).length = n)
    (l : List α) : (l.flatMap g).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a r ih => rw [List.flatMap_cons, List.length_append, ih, hg, List.length_cons, Nat.mul_succ]; omega

theorem ext_getD {α : Type} (d : α) {l m : List α} (h : l.length = m.length)
    (e : ∀ i, i < l.length → l.getD i d = m.getD i d) : l = m := by
  apply List.ext_getElem h
  intro i h1 h2
  have := e i h1
  rwa [getD_of_lt _ h1, getD_of_lt _ h2] at this

theorem getD_map_range {β : Type} (f : Nat → β) (n i : Nat) (d : β) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  split
  · next h => rw [getD_of_lt _ (by simpa using h)]; simp
  · next h => rw [getD_of_ge _ (by simpa using h)]

theorem getD_take {α : Type} (l : List α) (n i : Nat) (d : α) :
    (l.take n).getD i d = if i < n then l.getD i d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem getD_drop {α : Type} (l : List α) (n i : Nat) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_replicate {α : Type} (n i : Nat) (d : α) : (List.replicate n d).getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

end Sylvanite.Fips202
