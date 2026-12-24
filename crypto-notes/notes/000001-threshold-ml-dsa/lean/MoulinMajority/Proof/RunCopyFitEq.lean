import MoulinMajority.Proof.RunCopyFit
namespace MoulinMajority
open Finset Polynomial Moulin.Proof Shared.Games
variable {ι R : Type}

theorem basisC_coeff [CommRing R] (n : ℕ) (inv : R → R) (v : ι → R) (l : List ι) (a : ι) {k : ℕ} (hk : k < n) :
    rd (basisC n inv v l a) k = ((l.map fun b => C (inv (v a - v b)) * (Polynomial.X - C (v b))).prod).coeff k := by
  unfold basisC
  induction l using List.reverseRecOn generalizing k with
  | nil => simp [rd_tab, hk, coeff_one]
  | append_singleton l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepC, rd_tab, if_pos hk, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_comm (List.prod _), mul_assoc, coeff_C_mul, sub_mul, coeff_sub,
      coeff_C_mul, ih hk]
    cases k with
    | zero => simp
    | succ k => rw [if_neg (Nat.succ_ne_zero k), coeff_X_mul, Nat.add_sub_cancel, ih (by omega)]
theorem sum_range_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]

end MoulinMajority
