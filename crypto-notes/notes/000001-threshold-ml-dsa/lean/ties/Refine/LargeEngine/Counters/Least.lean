import Refine.LargeEngine.Proof.Layout.Least
/-! # The sweeps of the layout end by themselves -/
namespace Refine.LargeEngine.Build

theorem turn_cases (n : ℕ) (l : List ℕ) (i : ℕ) : turn n l i = l ∨ (turn n l i).sum < l.sum := by
  unfold turn
  split
  · rename_i c
    have hi : i < l.length := by
      by_contra u
      rw [getElem!_neg l i u] at c
      exact absurd c.1 (by decide)
    rw [getElem!_pos l i hi] at c
    rw [lowered hi]
    exact .inr (set_sum hi (by omega))
  · exact .inl rfl
theorem fold_cases (n : ℕ) (r : List ℕ) : ∀ l, r.foldl (turn n) l = l ∨ (r.foldl (turn n) l).sum < l.sum := by
  induction r with
  | nil => exact fun _ => .inl rfl
  | cons i r ih =>
    intro l
    rw [List.foldl_cons]
    rcases turn_cases n l i with e | e
    · rw [e]; exact ih l
    · rcases ih (turn n l i) with e' | e'
      · rw [e']; exact .inr e
      · exact .inr (e'.trans e)
theorem settled {n L : ℕ} : ∀ (j : ℕ) {l : List ℕ}, Even n L l → l.sum ≤ 2 * L + j → sweep n ((sweep n)^[j] l) = (sweep n)^[j] l := by
  intro j
  induction j with
  | zero =>
    intro l h s
    refine (fold_cases n (List.range l.length) l).resolve_right fun e => ?_
    have := (h.fold (List.range l.length)).le_sum
    omega
  | succ j ih =>
    intro l h s
    rcases fold_cases n (List.range l.length) l with e | e
    · rw [Function.iterate_fixed (f := sweep n) e]; exact e
    · rw [Function.iterate_succ_apply]; exact ih (h.fold _) (by rw [← sweep_eq] at e; omega)
/-- **Sweeps.** Further sweeps do not change the counts of blocks. -/
theorem least_same (n k : ℕ) : (sweep n)^[k] (least n) = least n :=
  Function.iterate_fixed (settled _ (even_start n) (by simp; omega)) k
end Refine.LargeEngine.Build
