import Mathlib
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
variable (k : ℕ)

section
variable {K V : Type} [BEq K] [LawfulBEq K]
def setBack (l : List (K × V)) (k : ℕ) (v : V) : List (K × V) :=
  l.zipIdx.map fun y => if y.2 + k + 1 = l.length then (y.1.1, v) else y.1
omit [BEq K] [LawfulBEq K] in
theorem setBack_cons (a : K × V) (l : List (K × V)) (k : ℕ) (v : V) :
    setBack (a :: l) k v = (if k = l.length then (a.1, v) else a) :: setBack l k v := by
  refine List.ext_getElem (by simp [setBack]) fun i h h' => ?_
  cases i with
  | zero => simp [setBack]
  | succ i =>
    simp only [setBack, List.getElem_map, List.getElem_zipIdx, List.getElem_cons_succ, List.length_cons, zero_add]
    exact if_congr (by omega) rfl rfl
def back (l : List (K × V)) (R : K) : Option ℕ := (l.reverse.map (·.1)).idxOf? R
theorem back_cons (a : K × V) (l : List (K × V)) (R : K) :
    back (a :: l) R = (back l R).or (if a.1 = R then some l.length else none) := by
  simp only [back, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.idxOf?, List.findIdx?_append,
    List.findIdx?_cons, List.findIdx?_nil, List.length_map, List.length_reverse, beq_iff_eq]
  split_ifs <;> simp
omit [LawfulBEq K] in
theorem back_lt {l : List (K × V)} {R : K} {n : ℕ} (h : back l R = some n) : n < l.length := by
  have := (List.findIdx?_eq_some_iff_getElem.1 h).1; simpa using this
theorem back_none {l : List (K × V)} {R : K} : back l R = none ↔ R ∉ l.map (·.1) := by
  simp only [back, List.idxOf?, List.findIdx?_eq_none_iff, List.map_reverse, List.mem_reverse, beq_eq_false_iff_ne]
  exact ⟨fun h e => h R e rfl, fun h x e e' => h (e' ▸ e)⟩
theorem lookup_setBack (l : List (K × V)) (hn : (l.map (·.1)).Nodup) (k : ℕ) (v : V) (R : K) :
    (setBack l k v).lookup R = if back l R = some k then some v else l.lookup R := by
  induction l with
  | nil => simp [setBack, back]
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [setBack_cons, back_cons]
    by_cases e : a.1 = R
    · have n : back l R = none := back_none.2 (e ▸ hn.1)
      obtain ⟨a1, a2⟩ := a
      obtain rfl : a1 = R := e
      rw [n]; by_cases t : k = l.length <;> simp [t, List.lookup, eq_comm]
    · have e' : (R == a.1) = false := by simpa using fun t => e t.symm
      have f : ∀ b : K × V, b.1 = a.1 → ∀ m : List (K × V), (b :: m).lookup R = m.lookup R := fun b hb m => by
        obtain ⟨b1, b2⟩ := b; obtain rfl : b1 = a.1 := hb; simp [List.lookup, e']
      rw [f _ (by split_ifs <;> rfl), f a rfl, ih hn.2, if_neg e, Option.or_none]
end
end MoulinMajority.Check
