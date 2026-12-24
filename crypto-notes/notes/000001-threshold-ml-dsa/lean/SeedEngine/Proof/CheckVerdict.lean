import SeedEngine.Proof.CheckTools

/-! # The terms of Verdict, and the form with no fold -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Polynomial

namespace Check
variable {H Λ : Type} [CommRing Λ] (π : Points H Λ)

/-- Over more than `f + d` holders, the weighted products of two sharings sum to the product of their values. -/
theorem sum_weight_mul {a : Λ} {f d : ℕ} {M : Finset H} {y y' : H → Λ} {v v' : Λ} (hM : f + d < #M)
    (h : π.Shares a M f y v) (h' : π.Shares a M d y' v') : ∑ j ∈ M, π.weight a M j * (y j * y' j) = v * v' := by
  obtain ⟨g, hd, rfl, hg⟩ := h
  obtain ⟨g', hd', rfl, hg'⟩ := h'
  rw [← eval_mul, ← interpolate (s := M) (v := π.x) (fun i _ j _ => π.apart i j)
    ((natDegree_mul_le.trans (add_le_add hd hd')).trans_lt hM)]
  exact sum_congr rfl fun j hj => by rw [eval_mul, hg j hj, hg' j hj]; rfl
end Check
open Check

theorem verdictTerms : VerdictTerms := by
  intro H σ I Λ _ _ _ π a f d M b b₀ Δ Δ₀ hM hb hΔ
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_weight_mul π hM (hb i s) (hΔ i s)

theorem noFold : NoFold := by
  intro H σ Λ _ π a f n M c c₀ s hX hY ⟨gZ, dZ, vZ, pZ⟩
  choose gX dX vX pX using hX
  choose gY dY vY pY using hY
  refine ⟨∑ i ∈ range n, gX i * gY i - gZ, (natDegree_sub_le _ _).trans (max_le ?_ (by omega)), ?_, fun j hj => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (by have := dX i; have := dY i; omega)
  · simp [eval_finsetSum, inner, vX, vY, vZ]
  · simp [eval_finsetSum, inner, pX _ j hj, pY _ j hj, pZ j hj]

end SeedEngine.Proof
