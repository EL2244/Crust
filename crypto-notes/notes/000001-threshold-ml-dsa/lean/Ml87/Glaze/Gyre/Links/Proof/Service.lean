import Ml87.Glaze.Gyre.Links.Proof.ServiceKem
-- A copy of `Gyre.Links.Proof.Service`, cut to what is used here, with no constant changed.
/-! # A telescoping sum over initial segments -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset Function
open scoped ENNReal BigOperators
variable {n : ℕ} {π : Primitives} (C : Finset (Fin n))

theorem telescope {ι : Type} [LinearOrder ι] (F : Finset ι → ℝ) (s : Finset ι) :
    ∑ x ∈ s, (F (s.filter (· < x)) - F (s.filter (· ≤ x))) = F ∅ - F s := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have na : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [sum_insert na, sum_congr rfl fun x hx => by
      rw [filter_insert, if_neg (ha x hx).not_gt, filter_insert, if_neg (ha x hx).not_ge], ih,
      filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha,
      filter_true_of_mem fun x hx => (mem_insert.1 hx).elim le_of_eq fun h => (ha x h).le]
    ring
end Gyre.Links
