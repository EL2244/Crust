import Glaze.Lasting.Statement.Sums

/-! # Interpolation off the known columns

On `2k - 1` columns outside `J` the handed polynomial equals the like sum of vectors. Interpolation on these columns is
linear in the vector, so the sum over the points is linear in the weights. -/

noncomputable section

namespace Glaze.Lasting

open Finset Polynomial
open scoped Classical

theorem passingClaim : PassingClaim := by
  intro F Digit _ _ ι R U tag y hι
  refine ⟨fun h => ?_, fun h => card_le_one.2 fun a ha b hb => hι ?_⟩
  · subst h
    ext δ
    split_ifs with hy <;> simp [passing, hy]
  · have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    exact mul_right_cancel₀ (sub_ne_zero.2 h) (by linear_combination hb' - ha')

theorem sumClaim : SumClaim := by
  intro F Digit _ _ ι k d pt col hι hpt hcol J hJ
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq (s := Jᶜ) (n := 2 * k - 1) (by rw [card_compl, Fintype.card_fin]; omega)
  let cov : (Fin (2 * k - 1 + d) → F) →ₗ[F] F := ∑ p, leval (pt p) ∘ₗ Lagrange.interpolate I col
  have hcov : ∀ U (M : F[X]), M.degree < (2 * k - 1 : ℕ) → (∀ c ∉ J, U c = M.eval (col c)) →
      cov U = ∑ p, M.eval (pt p) := fun U M hM hU => by
    have := Lagrange.eq_interpolate_of_eval_eq (s := I) (v := col) U hcol.injOn (f := M) (by rwa [hc])
      fun c hc => (hU c (mem_compl.1 (hI hc))).symm
    simp only [cov, LinearMap.sum_apply, LinearMap.comp_apply, leval_apply, ← this]
  refine ⟨fun U p => cov fun c => (Lagrange.basis univ pt p).eval (col c) * U c, cov, fun U S hS hU p => ?_, hcov, ?_⟩
  · have hk : 1 ≤ k := p.pos
    beta_reduce
    rw [hcov _ (Lagrange.basis univ pt p * S) ?_ fun c hc => by rw [hU c hc, eval_mul],
      sum_eq_single p (fun p' _ hp => by rw [eval_mul, Lagrange.eval_basis_of_ne hp.symm (mem_univ _), zero_mul]) (by simp),
      eval_mul, Lagrange.eval_basis_self hpt.injOn (mem_univ _), one_mul]
    refine (degree_mul_le _ _).trans_lt ?_
    rw [Lagrange.degree_basis hpt.injOn (mem_univ _), card_univ, Fintype.card_fin,
      show 2 * k - 1 = (k - 1) + k by omega, Nat.cast_add]
    exact WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hS
  · intro Row _ U tag U₀ tag₀ y W R Δ G hW hR pass hΔ hJ'
    have same : ∀ c ∉ J, U₀ c + ∑ r, (W r).eval (col c) * U r c = R.eval (col c) := fun c hc => by
      by_contra hne
      have h1 := (passingClaim F Digit ι _ _ (tag₀ c + ∑ r, (W r).eval (col c) * tag r c) (y c) hι).2 (Ne.symm hne)
      exact hc (hJ' c (le_antisymm ((card_le_card inter_subset_right).trans h1) (card_pos.2 ⟨_, hΔ c⟩)))
    have e : (fun c => U₀ c + ∑ r, (W r).eval (col c) * U r c) =
        ∑ r, ∑ p, (W r).eval (pt p) • (fun c => (Lagrange.basis univ pt p).eval (col c) * U r c) + U₀ := by
      funext c
      rw [Pi.add_apply, add_comm, Finset.sum_apply, add_left_inj]
      refine sum_congr rfl fun r _ => ?_
      have := Lagrange.eq_interpolate (s := univ) (v := pt) hpt.injOn (f := W r) (by simpa using hW r)
      conv_lhs => rw [this, Lagrange.interpolate_apply, eval_finsetSum, sum_mul]
      rw [Finset.sum_apply]
      exact sum_congr rfl fun p _ => by simp [mul_assoc]
    rw [← hcov _ R hR same, e, map_add, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]

end Glaze.Lasting

end
