import QuorumLock.Proof.Span.Interpolation
/-! # The rank of the vectors of a relation -/
open Polynomial Lagrange Finset

namespace QuorumLock.Interp
variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

section rank
variable {G : Type*} [Fintype G] [DecidableEq G]

def uvec (s : Finset ι) (v : ι → F) (D : ℕ) (grp : ι → G) (lam : ι → F) (g : G) : Fin D → F :=
  fun i => ∑ j ∈ s, (if grp j = g then lam j else 0) * v j ^ (i : ℕ)

omit [Fintype G] in
theorem uvec_ne_zero {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) {D : ℕ} (grp : ι → G)
    (lam : ι → F) (g : G) (hg : (s.filter (fun j => grp j = g)).card ≤ D)
    (j0 : ι) (hj0 : j0 ∈ s) (hg0 : grp j0 = g) (hl0 : lam j0 ≠ 0) : uvec s v D grp lam g ≠ 0 := by
  intro h0
  have hZ : Set.InjOn v (s.filter (fun j => grp j = g) : Set ι) :=
    hv.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1)
  have := vandermonde_indep hZ hg lam (fun i hi => by
    have h1 := congrFun h0 ⟨i, hi⟩
    simp only [uvec, Pi.zero_apply] at h1
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp) j0 (Finset.mem_filter.2 ⟨hj0, hg0⟩)
  exact hl0 this

theorem big_family [DecidableEq F] {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) {D : ℕ}
    (grp : ι → G) (lam : ι → F) (hu : ∀ g, uvec s v D grp lam g ≠ 0) (G1 : Finset G)
    (hG1 : Module.finrank F (Submodule.span F (Set.range (uvec s v D grp lam))) < G1.card) :
    D < (s.filter (fun j => grp j ∈ G1 ∧ lam j ≠ 0)).card := by
  classical
  set u := uvec s v D grp lam with hu_def
  by_contra hc; push Not at hc
  have hdep : ¬ LinearIndependent F (fun g : G1 => u g) := by
    intro hli
    have h1 := linearIndependent_iff_card_eq_finrank_span.1 hli
    have h2 : Module.finrank F (Submodule.span F (Set.range (fun g : G1 => u g))) ≤
        Module.finrank F (Submodule.span F (Set.range u)) :=
      Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩))
    simp only [Set.finrank, Fintype.card_coe] at h1
    omega
  obtain ⟨c, hc0, g0, hg0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let c' : G → F := fun g => if h : g ∈ G1 then c ⟨g, h⟩ else 0
  have hc'out : ∀ g, g ∉ G1 → c' g = 0 := fun g hg => by simp [c', hg]
  set Z := s.filter (fun j => grp j ∈ G1 ∧ lam j ≠ 0) with hZ
  have hsum : ∀ i : Fin D, ∑ j ∈ s, (c' (grp j) * lam j) * v j ^ (i : ℕ) = 0 := by
    intro i
    have h3 := congrFun hc0 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    rw [← h3]
    simp only [u, uvec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : grp j ∈ G1
    · rw [Finset.sum_eq_single ⟨grp j, hj⟩]
      · simp [c', hj]; ring
      · intro b _ hb; rw [if_neg (fun h => hb (Subtype.ext h.symm))]; ring
      · simp
    · rw [hc'out _ hj]
      rw [Finset.sum_eq_zero]; · ring
      intro b _; rw [if_neg (fun (h : grp j = (b : G)) => hj (by rw [h]; exact b.2))]; ring
  have hZinj : Set.InjOn v (Z : Set ι) := hv.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1)
  have hrel := vandermonde_indep hZinj hc (fun j => c' (grp j) * lam j) (fun i hi => by
    rw [← hsum ⟨i, hi⟩]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjZ
    simp only [Finset.mem_filter, not_and, not_not] at hjZ
    by_cases hg : grp j ∈ G1
    · rw [hjZ hj hg]; ring
    · rw [hc'out _ hg]; ring)
  obtain ⟨j, hjs, hjg, hjl⟩ : ∃ j ∈ s, grp j = (g0 : G) ∧ lam j ≠ 0 := by
    by_contra hn; push Not at hn
    apply hu g0; funext i
    simp only [uvec, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    split_ifs with h
    · rw [hn j hj h]; ring
    · ring
  have hjZ : j ∈ Z := Finset.mem_filter.2 ⟨hjs, by rw [hjg]; exact g0.2, hjl⟩
  have := hrel j hjZ
  simp only [hjg, c', g0.2, dif_pos] at this
  exact mul_ne_zero hg0 hjl this

theorem rank_bound [DecidableEq F] {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) {D : ℕ}
    (grp : ι → G) (lam : ι → F) (hu : ∀ g, uvec s v D grp lam g ≠ 0)
    (hT : (s.filter (fun j => lam j ≠ 0)).card ≤ 2 * D) :
    Fintype.card G ≤ 2 * Module.finrank F (Submodule.span F (Set.range (uvec s v D grp lam))) + 1 := by
  classical
  set ρ := Module.finrank F (Submodule.span F (Set.range (uvec s v D grp lam)))
  by_contra hc; push Not at hc
  obtain ⟨G1, -, hG1⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G)) (n := ρ + 1)
    (by rw [Finset.card_univ]; omega)
  obtain ⟨G2, hG2s, hG2⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ G1 : Finset G)) (n := ρ + 1)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
  have h1 := big_family hv grp lam hu G1 (by omega)
  have h2 := big_family hv grp lam hu G2 (by omega)
  have hdisj : Disjoint (s.filter (fun j => grp j ∈ G1 ∧ lam j ≠ 0)) (s.filter (fun j => grp j ∈ G2 ∧ lam j ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have a1 := (Finset.mem_filter.1 hj1).2.1
    have a2 := hG2s (Finset.mem_filter.1 hj2).2.1
    exact (Finset.mem_sdiff.1 a2).2 a1
  have hsub : (s.filter (fun j => grp j ∈ G1 ∧ lam j ≠ 0)) ∪ (s.filter (fun j => grp j ∈ G2 ∧ lam j ≠ 0)) ⊆
      s.filter (fun j => lam j ≠ 0) := by
    intro j hj
    rcases Finset.mem_union.1 hj with h | h <;>
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

end rank

section arith
theorem rat_agree {A A' l eps eps' : F[X]} {Dk e : ℕ} (hA : A.natDegree ≤ Dk) (hA' : A'.natDegree ≤ Dk)
    (he : eps.natDegree ≤ e) (he' : eps'.natDegree ≤ e) (Z : Finset F) (hZ : Dk + e + 1 ≤ Z.card)
    (hnz : ∀ x ∈ Z, l.eval x ≠ 0 ∧ eps.eval x ≠ 0 ∧ eps'.eval x ≠ 0)
    (hag : ∀ x ∈ Z, A.eval x / (l.eval x * eps.eval x) = A'.eval x / (l.eval x * eps'.eval x)) :
    A * eps' = A' * eps := by
  have hR : (A * eps' - A' * eps).natDegree ≤ Dk + e :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  have h0 : A * eps' - A' * eps = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hnz x hx
      have := hag x hx
      rw [div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h3)] at this
      simp only [eval_sub, eval_mul]
      apply mul_left_cancel₀ h1
      linear_combination this
    · omega
  exact sub_eq_zero.1 h0
end arith
end QuorumLock.Interp
open Finset Matrix
namespace QuorumLock.Interp
variable {F : Type*} [Field F]
theorem rank_u_add_rank_a_le {G : Type*} [Fintype G] [DecidableEq G] {K D : ℕ}
    (a : G → Fin K → F) (u : G → Fin D → F)
    (h : ∀ k i, ∑ g, a g k * u g i = 0) :
    Module.finrank F (Submodule.span F (Set.range u)) + Module.finrank F (Submodule.span F (Set.range a))
      ≤ Fintype.card G := by
  let φ : (G → F) →ₗ[F] (Fin K → F) := Fintype.linearCombination F a
  have hrange : LinearMap.range φ = Submodule.span F (Set.range a) := Fintype.range_linearCombination F a
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, Module.finrank_fintype_fun_eq_card] at hsum
  let U : Matrix G (Fin D) F := fun g i => u g i
  have hrow : Module.finrank F (Submodule.span F (Set.range u)) = U.rank := by
    rw [Matrix.rank_eq_finrank_span_row]; rfl
  have hcol : U.rank = Module.finrank F (Submodule.span F (Set.range Uᵀ)) := Matrix.rank_eq_finrank_span_cols U
  have hle : Submodule.span F (Set.range Uᵀ) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, Fintype.linearCombination_apply]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.transpose_apply, U]
    rw [← h k i]; refine Finset.sum_congr rfl (fun g _ => ?_)
    show u g i * a g k = a g k * u g i; ring
  have := Submodule.finrank_mono hle
  omega
end QuorumLock.Interp
