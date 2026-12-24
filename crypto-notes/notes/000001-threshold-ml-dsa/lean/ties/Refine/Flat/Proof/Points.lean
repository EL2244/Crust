import Aggregate.Flat.Statement.DigestRing
/-! # Lists of the code as points and tables -/
namespace Refine.Flat
variable {α β : Type} [Inhabited α] {R : α → β → Prop} {v : List α} {n : ℕ} {p q : ℕ → β}

/-- The list has n entries, which stand for the first n values of p. -/
def Pt (R : α → β → Prop) (v : List α) (n : ℕ) (p : ℕ → β) : Prop := v.length = n ∧ ∀ i < n, R v[i]! (p i)

theorem Pt.congr (h : Pt R v n p) (e : ∀ i < n, p i = q i) : Pt R v n q := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Pt.get (h : Pt R v n p) {i : ℕ} (hi : i < v.length) : R v[i] (p i) := by
  have := h.2 i (h.1 ▸ hi)
  rwa [getElem!_pos v i hi] at this
theorem Pt.nil : Pt R [] 0 p := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Pt.set (h : Pt R v n p) {k : ℕ} {x : α} {y : β} (hx : R x y) : Pt R (v.set k x) n (Function.update p k y) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have hv : i < v.length := h.1 ▸ hi
  rw [getElem!_pos _ i (by simpa using hv), List.getElem_set]
  split
  · subst k; simpa using hx
  · rw [Function.update_of_ne (Ne.symm ‹_›)]; exact h.get hv
theorem Pt.push (h : Pt R v n p) {x : α} {y : β} (hx : R x y) : Pt R (v ++ [x]) (n + 1) (Function.update p n y) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have hl := h.1
  rw [getElem!_pos _ i (by simp; omega)]
  by_cases e : i = n
  · subst e; simpa [List.getElem_append_right hl.le, hl] using hx
  · rw [List.getElem_append_left (by omega), Function.update_of_ne e]; exact h.get (by omega)
theorem Pt.append {w : List α} {m : ℕ} (h : Pt R v n p) (h' : Pt R w m q) :
    Pt R (v ++ w) (n + m) (Aggregate.Flat.cat n p q) := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  have hl := h.1
  have hl' := h'.1
  rw [getElem!_pos _ i (by simp; omega), Aggregate.Flat.cat]
  split
  · rw [List.getElem_append_left (by omega)]; exact h.get (by omega)
  · rw [List.getElem_append_right (by omega)]; simpa [hl] using h'.get (i := i - n) (by omega)
theorem Pt.take (h : Pt R v n p) {a : ℕ} (ha : a ≤ n) : Pt R (v.take a) a p := by
  have hl := h.1
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; omega), List.getElem_take]; exact h.get (by omega)
theorem Pt.drop (h : Pt R v n p) (a : ℕ) : Pt R (v.drop a) (n - a) fun i => p (a + i) := by
  have hl := h.1
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; omega), List.getElem_drop]; exact h.get (by omega)

end Refine.Flat
