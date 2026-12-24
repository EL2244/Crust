import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

theorem sum_range' {M : Type} [AddCommMonoid M] (g : ℕ → M) (d s : ℕ) :
    ((List.range' s d).map g).sum = ∑ k ∈ Finset.range d, g (s + k) := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [show s + 1 + k = s + (k + 1) by omega]

end Gyre.Async.Hiding
