import Nunatak.Engine.Proof.Check.HidesTwo
/-! # A changed pair fails -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial Common
open scoped ENNReal

theorem changedPair : ChangedPair := by
  intro E K _ _ _ φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pts hpts δ hδ
  have hW4 : 2 * width pr.sum 4 < 2 ^ 16 := hfit 4 (by simp)
  have hA : lag nd 0 (width pr.sum 4) 0 (pts 4) ≠ 0 := lag_zero_ne nd hnd (by omega) (hpts 4)
  set a := pair₁ φ nd pr u l₁ w st₁ pts with ha
  set A := lag nd 0 (width pr.sum 4) 0 (pts 4)
  set B := takeAt nd 0 (width pr.sum 4) (ext 0 (vecAt φ nd pr (fun _ => 1) v pts 4).1) (pts 4)
  have hkey : ∀ pv, test (a + δ) (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts) →
      δ.1 * (A * pv + B) = δ.2 := by
    intro pv ht
    have h0 := complete φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pv pts
    rw [← ha] at h0
    have h1 := pair₂_fst φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts
    unfold test at ht h0
    simp only [Prod.fst_add, Prod.snd_add] at ht
    rw [← h1]
    linear_combination ht - h0
  by_cases h1 : δ.1 = 0
  · have h2 : δ.2 ≠ 0 := fun e => hδ (Prod.ext h1 e)
    refine le_trans (le_of_eq ?_) zero_le
    refine (mean_ind_eq_zero _ _).2 fun pv _ ht => h2 ?_
    have := hkey pv ht
    rw [h1, zero_mul] at this
    exact this.symm
  · refine (mean_mono _ fun pv _ => ind_mono fun ht => (show pv ∈ ({(δ.2 / δ.1 - B) / A} : Set E) from ?_)).trans
      ((mean_unif_set _ 1 (by simp)).trans (by simp))
    have := hkey pv ht
    rw [Set.mem_singleton_iff, eq_div_iff hA, eq_sub_iff_add_eq, eq_div_iff h1]
    linear_combination this

end Nunatak.Engine.Check
