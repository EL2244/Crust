import Refine.Ogive.Statement.Circuit
/-! # The counter of the rule Table

Since each step of the rule settles one index for good, the lists of small and large indexes end before the count does. -/
namespace Refine.Ogive.Counters

/-- The rule gives the same lists at each count from the number of open indexes on. -/
theorem settleAlias_same : ∀ (k k' : ℕ) (n thr other small large : List ℕ), small.length + large.length ≤ k →
    small.length + large.length ≤ k' → settleAlias k n thr other small large = settleAlias k' n thr other small large := by
  intro k
  induction k with
  | zero =>
    intro k' n thr other small large h _
    obtain rfl : small = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases k' <;> rfl
  | succ k ih =>
    intro k' n thr other small large h h'
    match k', small, large with
    | 0, [], _ | _ + 1, [], _ | _ + 1, _ :: _, [] => rfl
    | 0, _ :: _, _ => simp at h'
    | k' + 1, s :: small, big :: large =>
      simp only [settleAlias]
      refine ih _ _ _ _ _ _ ?_ ?_ <;> split <;> simp at h h' ⊢ <;> omega

/-- The table is the result of the rule at each count from the number of masses on. -/
theorem aliasTable_same (g k : ℕ) (h : (masses g).length ≤ k) :
    let n := (masses g).modify 0 (· + (2 ^ (80 + g) - (masses g).sum))
    let all := (List.range n.length).reverse
    aliasTable g = settleAlias k n (n.map fun _ => 0) all.reverse (all.filter (n[·]! < 2 ^ 80)) (all.filter (2 ^ 80 ≤ n[·]!)) := by
  intro n all
  have e : (all.filter (n[·]! < 2 ^ 80)).length + (all.filter (2 ^ 80 ≤ n[·]!)).length = n.length := by
    have := List.length_eq_length_filter_add (l := all) (n[·]! < 2 ^ 80)
    simp only [← decide_not, not_lt] at this
    rw [← this]; simp [all]
  exact settleAlias_same _ _ _ _ _ _ _ e.le (e.le.trans (by simpa [n] using h))
end Refine.Ogive.Counters
