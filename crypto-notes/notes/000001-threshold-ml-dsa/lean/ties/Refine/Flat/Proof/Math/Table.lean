import Refine.Flat.Proof.Math.Ext
import Refine.Flat.Proof.Points
/-! # A table of eq that doubles in place -/
namespace Refine.Flat
open Aggregate.Flat (eqR)

variable {α R : Type} [Inhabited α] [CommRing R] {I : α → R → Prop} {t : List α} {N k i : ℕ} {s : R} {p : ℕ → R}

/-- The table holds the values on k coordinates, and the first i of them are split by coordinate k. -/
structure Doubling (I : α → R → Prop) (t : List α) (N : ℕ) (s : R) (p : ℕ → R) (k i : ℕ) : Prop where
  length : t.length = N
  low : ∀ j < i, I t[j]! (s * eqR (k + 1) p j)
  high : ∀ j < i, I t[2 ^ k + j]! (s * eqR (k + 1) p (2 ^ k + j))
  rest : ∀ j, i ≤ j → j < 2 ^ k → I t[j]! (s * eqR k p j)

theorem set_get {l : List α} {a j : ℕ} {x : α} (ha : a < l.length) : (l.set a x)[j]! = if j = a then x else l[j]! := by
  split
  · subst j; rw [getElem!_pos _ _ (by simpa), List.getElem_set_self]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›), List.getElem!_eq_getElem?_getD]

theorem Doubling.start {x : α} (hl : t.length = N) (hN : 0 < N) (hx : I x s) : Doubling I (t.set 0 x) N s p 0 0 := by
  refine ⟨by simpa, by simp, by simp, fun j _ hj => ?_⟩
  obtain rfl : j = 0 := by simpa using hj
  rw [set_get (by omega), if_pos rfl, eqR_zero, mul_one]; exact hx
theorem Doubling.step (h : Doubling I t N s p k i) (hi : i < 2 ^ k) (hN : 2 ^ (k + 1) ≤ N) {a b : α}
    (ha : I a (s * eqR k p i - s * eqR k p i * p k)) (hb : I b (s * eqR k p i * p k)) :
    Doubling I ((t.set i a).set (2 ^ k + i) b) N s p k (i + 1) := by
  have hl := h.length
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
  have e (j : ℕ) : ((t.set i a).set (2 ^ k + i) b)[j]! = if j = 2 ^ k + i then b else if j = i then a else t[j]! := by
    rw [set_get (by simp; omega), set_get (by omega)]
  refine ⟨by simpa, fun j hj => ?_, fun j hj => ?_, fun j hj hj' => ?_⟩ <;> rw [e]
  · rw [if_neg (by omega)]
    split
    · subst j; rw [eqR_low p hi, ← mul_assoc, mul_one_sub]; exact ha
    · exact h.low j (by omega)
  · split
    · obtain rfl : j = i := by omega
      rw [eqR_high p hi, ← mul_assoc]; exact hb
    · rw [if_neg (by omega)]; exact h.high j (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h.rest j (by omega) hj'
theorem Doubling.next (h : Doubling I t N s p k (2 ^ k)) : Doubling I t N s p (k + 1) 0 := by
  refine ⟨h.length, by simp, by simp, fun j _ hj => ?_⟩
  by_cases c : j < 2 ^ k
  · exact h.low j c
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    exact h.high u (by omega)
theorem Doubling.done (h : Doubling I t (2 ^ k) s p k 0) : Pt I t (2 ^ k) fun j => s * eqR k p j :=
  ⟨h.length, fun j hj => h.rest j (Nat.zero_le _) hj⟩

end Refine.Flat
