import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem evalCol_from (k : ℕ) : ∀ (l : List A) (n : ℕ),
    ((l.zipIdx n).map fun x => (k : A) ^ x.2 * x.1).sum =
      ((List.range l.length).map fun i => (k : A) ^ (n + i) * l.getD i 0).sum
  | [], n => by simp
  | a :: l, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, evalCol_from k l (n + 1), List.length_cons,
      List.range_succ_eq_map, List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_zero]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    rw [show n + 1 + i = n + (i + 1) by omega]

theorem evalCol_eq (col : List A) (k : ℕ) :
    evalCol col k = ((List.range col.length).map fun i => (k : A) ^ i * col.getD i 0).sum := by
  unfold evalCol
  rw [evalCol_from]
  simp

end Gyre.Async.Hiding
