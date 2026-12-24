import QuorumLock.Proof.Span.Rank
import QuorumLock.Proof.Span.Kernels
/-! # Tables of multipliers of low rank -/
open Finset Matrix
open Module Classical
namespace QuorumLock
namespace LowRank
open Polynomial Finset Module Classical
variable {F : Type*} [Field F] [Fintype F] {ι : Type*} [DecidableEq ι]

noncomputable def av {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) (g : Fin r) : Fin (K+1) → F := Fin.cons 1 (H g)

theorem rank_A {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) :
    finrank F (LinearMap.range (Matrix.vecMulLinear (Kernels.A H))) ≤ finrank F (Submodule.span F (Set.range (av H))) := by
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  have : Matrix.vecMulLinear (Kernels.A H) v = ∑ i, v i • av H i := by
    ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply, av, Kernels.A]
  rw [this]; exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem kernel_dim {r K D : ℕ} (H : Matrix (Fin r) (Fin K) F) {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s)
    (grp : ι → Fin r) (lam : ι → F)
    (hrel : ∀ (k : Fin (K+1)) (i : Fin D), ∑ j ∈ s, lam j * av H (grp j) k * v j ^ (i : ℕ) = 0)
    (hD : ∀ g, (s.filter (fun j => grp j = g)).card ≤ D)
    (hmeet : ∀ g, ∃ j ∈ s, grp j = g ∧ lam j ≠ 0)
    (hT : (s.filter (fun j => lam j ≠ 0)).card ≤ 2 * D) (hr : 1 ≤ r) :
    max 1 (r / 2) ≤ finrank F (Kernels.lk H) := by
  have hu : ∀ g, Interp.uvec s v D grp lam g ≠ 0 := by
    intro g; obtain ⟨j, hj, e, l⟩ := hmeet g
    exact Interp.uvec_ne_zero hv grp lam g (hD g) j hj e l
  have h1 := Interp.rank_bound hv grp lam hu hT
  have br : ∀ k i, ∑ g, av H g k * Interp.uvec s v D grp lam g i = 0 := by
    intro k i; rw [← hrel k i]
    simp only [Interp.uvec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single (grp j)]
    · simp only [if_true]; ring
    · intro g _ ne; rw [if_neg (Ne.symm ne)]; ring
    · simp
  have h2 := Interp.rank_u_add_rank_a_le (av H) (Interp.uvec s v D grp lam) br
  have h3 := Kernels.lk_rank H
  have h4 := rank_A H
  have pos : 1 ≤ finrank F (Submodule.span F (Set.range (Interp.uvec s v D grp lam))) := by
    by_contra c; push Not at c
    have : Submodule.span F (Set.range (Interp.uvec s v D grp lam)) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [Submodule.span_eq_bot] at this
    exact hu ⟨0, hr⟩ (this _ ⟨_, rfl⟩)
  simp only [Fintype.card_fin] at h1 h2
  omega

theorem low_rank_count {r K : ℕ} (hr : 1 ≤ r) (hQ : 3 ≤ Fintype.card F) (ι : Type*) [DecidableEq ι] :
    (univ.filter (fun H : Matrix (Fin r) (Fin K) F => ∃ (D : ℕ) (s : Finset ι) (v : ι → F) (grp : ι → Fin r) (lam : ι → F),
        Set.InjOn v s ∧ (∀ (k : Fin (K+1)) (i : Fin D), ∑ j ∈ s, lam j * av H (grp j) k * v j ^ (i : ℕ) = 0) ∧
        (∀ g, (s.filter (fun j => grp j = g)).card ≤ D) ∧ (∀ g, ∃ j ∈ s, grp j = g ∧ lam j ≠ 0) ∧
        (s.filter (fun j => lam j ≠ 0)).card ≤ 2 * D)).card * Fintype.card F ^ (max 1 (r / 2) * max 1 (r / 2)) ≤
      2 * Fintype.card F ^ ((r - 1) * max 1 (r / 2) + (r - max 1 (r / 2)) * K) := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (Kernels.count_pow (ρ := max 1 (r / 2)) hr hQ)
  intro H hH
  obtain ⟨D, s, v, grp, lam, a, b, c, d, e⟩ := (Finset.mem_filter.1 hH).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, kernel_dim H a grp lam b c d e hr⟩

theorem fractions_agree {G : Type*} {S : Finset ι} {x : ι → F} (hx : Set.InjOn x S) (grp : ι → G) [DecidableEq G]
    {A A' l eps eps' : F[X]} {Dk e : ℕ} (hA : A.natDegree ≤ Dk) (hA' : A'.natDegree ≤ Dk)
    (he : eps.natDegree ≤ e) (he' : eps'.natDegree ≤ e) (hk hk' : G → F)
    (h1 : ∀ j ∈ S, l.eval (x j) ≠ 0 ∧ eps.eval (x j) ≠ 0 ∧ eps'.eval (x j) ≠ 0)
    (f1 : ∀ j ∈ S, hk (grp j) = A.eval (x j) / (l.eval (x j) * eps.eval (x j)))
    (f2 : ∀ j ∈ S, hk' (grp j) = A'.eval (x j) / (l.eval (x j) * eps'.eval (x j)))
    (Gs : Finset G) (hag : ∀ g ∈ Gs, hk g = hk' g) (hcnt : Dk + e + 1 ≤ (S.filter (fun j => grp j ∈ Gs)).card) :
    ∀ j ∈ S, hk (grp j) = hk' (grp j) := by
  have hZ : Dk + e + 1 ≤ ((S.filter (fun j => grp j ∈ Gs)).image x).card := by
    rw [Finset.card_image_of_injOn (hx.mono (by intro a ha; exact (Finset.mem_filter.1 ha).1))]; exact hcnt
  have eq := Interp.rat_agree hA hA' he he' _ hZ
    (by intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy; exact h1 j (Finset.mem_filter.1 hj).1)
    (by intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        have hj' := Finset.mem_filter.1 hj
        rw [← f1 j hj'.1, ← f2 j hj'.1]; exact hag _ hj'.2)
  intro j hj
  obtain ⟨a, b, c⟩ := h1 j hj
  rw [f1 j hj, f2 j hj, div_eq_div_iff (mul_ne_zero a b) (mul_ne_zero a c)]
  have := congrArg (fun p => p.eval (x j)) eq
  simp only [eval_mul] at this
  linear_combination (l.eval (x j)) * this

end LowRank
end QuorumLock
