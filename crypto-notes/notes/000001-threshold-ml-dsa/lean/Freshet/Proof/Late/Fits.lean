import ShortLived.Proof.Kept
/-! # Challenges that fit the budget are all kept -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived Classical Finset

theorem kept_of_fits {S : Signer} {cs : ℕ → Fin 256 → ℤ} (h : Fits S.B (List.ofFn fun k : Fin S.cap => cs k)) {k : ℕ}
    (hk : k < S.cap) : kept S cs k = cs k := by
  rw [kept_eq hk, keptAt, if_pos ((fits_iff k).2 fun j => le_trans ?_ (h j))]
  rw [List.map_ofFn, List.sum_ofFn]
  refine le_trans ?_ (Fin.sum_univ_eq_sum_range (fun i => charge (cs i) j) S.cap).ge
  refine le_trans ?_ (sum_le_sum_of_subset (range_subset_range.2 hk))
  rw [sum_range_succ]
  exact add_le_add (sum_le_sum fun i _ => charge_keptAt_le i j) le_rfl
end Freshet.Core.Late
