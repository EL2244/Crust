import Freshet.Statement.Bounds
/-! # The proof of `LinearRelease`: each challenge past the first leaves the span of those before it. -/
open Finset
open scoped BigOperators
namespace Freshet.Bounds

theorem linearRelease_core : LinearRelease := by
  intro F _ n m v e h
  rcases m with _ | k
  · omega
  -- The vectors `v_{b+1}`, for `b < k`, are linearly independent.
  let w : Fin k → Fin n → F := fun b => v b.succ
  have hind : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    classical
    let S : Finset (Fin k) := univ.filter fun b => g b ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, by simp [S, hb]⟩
    set bs := S.max' hS with hbs
    have hgbs : g bs ≠ 0 := by
      have := S.max'_mem hS
      simpa [S] using this
    have hzero : ∀ b, bs < b → g b = 0 := by
      intro b hb
      by_contra hgb
      have : b ≤ bs := S.le_max' b (by simp [S, hgb])
      exact absurd hb (not_lt.mpr this)
    -- Pair the vanishing combination with the state `e_{bs}` (index `bs` of `Fin (k + 1)`).
    let a : Fin (k + 1) := bs.castSucc
    have hdot : ∑ i, (∑ b, g b • w b) i * e a i = 0 := by
      rw [hg]; simp
    have hexp : ∑ i, (∑ b, g b • w b) i * e a i = ∑ b, g b * ∑ i, w b i * e a i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    have hone : ∑ b, g b * ∑ i, w b i * e a i = g bs * ∑ i, w bs i * e a i := by
      rw [Finset.sum_eq_single bs]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with hlt | hgt
        · have : b.succ ≤ a := by
            simp only [a, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt
          rw [(h a b.succ).2 this, mul_zero]
        · rw [hzero b hgt, zero_mul]
      · intro hb; exact absurd (mem_univ bs) hb
    have hne' : ∑ i, w bs i * e a i ≠ 0 := by
      intro h0
      have := (h a bs.succ).1 h0
      simp only [a, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at this
      omega
    exact (mul_ne_zero hgbs hne') (by rw [← hone, ← hexp, hdot])
  have := hind.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
  omega

end Freshet.Bounds
