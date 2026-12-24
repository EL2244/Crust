import SeedEngine.Specified.Statement.Strings

/-! # The count of strings never ends a reading before the bytes do -/
namespace SeedEngine.Specified.Enough

/-- If each rule reads at least one byte, any two counts of strings from the number of bytes on give the same values. -/
theorem readOn_eq : ∀ (n m : ℕ) (ds : List Rule) (w : List (Fin 256)), (∀ d ∈ ds, 0 < d.bytes) → w.length ≤ n → w.length ≤ m →
    readOn n ds w = readOn m ds w
  | n, m, [], w, _, _, _ => by cases n <;> cases m <;> rfl
  | 0, 0, _ :: _, _, _, _, _ => rfl
  | 0, m + 1, d :: ds, w, h, hn, _ => by
    have := h d (by simp); simp only [readOn]; rw [if_pos (by omega)]
  | n + 1, 0, d :: ds, w, h, _, hm => by
    have := h d (by simp); simp only [readOn]; rw [if_pos (by omega)]
  | n + 1, m + 1, d :: ds, w, h, hn, hm => by
    have hd := h d (by simp)
    have l : (w.drop d.bytes).length = w.length - d.bytes := List.length_drop
    simp only [readOn]
    rw [readOn_eq n m ds _ (fun e he => h e (by simp [he])) (by omega) (by omega), readOn_eq n m (d :: ds) _ h (by omega) (by omega)]

/-- The same for the marks of refused strings. -/
theorem refusals_eq : ∀ (n m : ℕ) (ds : List Rule) (w : List (Fin 256)), (∀ d ∈ ds, 0 < d.bytes) → w.length ≤ n → w.length ≤ m →
    refusals n ds w = refusals m ds w
  | n, m, [], w, _, _, _ => by cases n <;> cases m <;> rfl
  | 0, 0, _ :: _, _, _, _, _ => rfl
  | 0, m + 1, d :: ds, w, h, hn, _ => by
    have := h d (by simp); simp only [refusals]; rw [if_pos (by omega)]
  | n + 1, 0, d :: ds, w, h, _, hm => by
    have := h d (by simp); simp only [refusals]; rw [if_pos (by omega)]
  | n + 1, m + 1, d :: ds, w, h, hn, hm => by
    have hd := h d (by simp)
    have l : (w.drop d.bytes).length = w.length - d.bytes := List.length_drop
    simp only [refusals]
    rw [refusals_eq n m ds _ (fun e he => h e (by simp [he])) (by omega) (by omega), refusals_eq n m (d :: ds) _ h (by omega) (by omega)]

/-- At the count that a course takes, more strings change no value and no mark. -/
theorem course {Tail : Type} (c : Course Tail) (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (t : Tail) (k : Fin c.parts) (j : ℕ) :
    c.values t k = readOn (c.length k + j) (c.rules k) (List.ofFn (c.cut t k)) ∧
    c.refused t k = refusals (c.length k + j) (c.rules k) (List.ofFn (c.cut t k)) :=
  ⟨readOn_eq _ _ _ _ (fun d hd => (ok k d hd).1) (by simp) (by simp), refusals_eq _ _ _ _ (fun d hd => (ok k d hd).1) (by simp) (by simp)⟩

end SeedEngine.Specified.Enough
