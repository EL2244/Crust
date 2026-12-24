import Quantum.Proof.RangeDepthPlan
/-! # Rotations by a skew matrix: lengths and derivatives -/
noncomputable section
namespace Quantum.Deep.Rot
open Classical Matrix Finset
variable {n m O : Type} [Fintype n] [Fintype m] [Fintype O]

theorem len_eq (v : n → ℂ) : len v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by rw [EuclideanSpace.norm_eq]; rfl
theorem len_nonneg (v : n → ℂ) : 0 ≤ len v := Real.sqrt_nonneg _
theorem len_sq (v : n → ℂ) : len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem len_add (v w : n → ℂ) : len (v + w) ≤ len v + len w := by
  simp only [len_eq, WithLp.toLp_add]; exact norm_add_le _ _
theorem len_neg (v : n → ℂ) : len (-v) = len v := by simp [len]
theorem len_zero {v : n → ℂ} (h : len v ≤ 0) : v = 0 := by
  rw [len_eq, norm_le_zero_iff] at h
  simpa using congrArg WithLp.ofLp h
theorem dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((len v ^ 2 : ℝ) : ℂ) := by
  rw [len_sq, dotProduct, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem len_unitary {M : Matrix n n ℂ} (h : Mᴴ * M = 1) (v : n → ℂ) : len (M *ᵥ v) = len v := by
  have : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
  rw [dot_self, dot_self, Complex.ofReal_inj] at this
  exact (pow_left_inj₀ (len_nonneg _) (len_nonneg _) two_ne_zero).1 this
theorem rot_add (J : Matrix n n ℂ) (t u : ℝ) : rot J (t + u) = rot J t * rot J u := by
  unfold rot; rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl J).smul_left t).smul_right u)
theorem rot_zero (J : Matrix n n ℂ) : rot J 0 = 1 := by unfold rot; rw [zero_smul, NormedSpace.exp_zero]
theorem rot_cancel (J : Matrix n n ℂ) (t : ℝ) : rot J t * rot J (-t) = 1 := by rw [← rot_add, add_neg_cancel, rot_zero]
theorem len_rot {J : Matrix n n ℂ} (h : Jᴴ = -J) (t : ℝ) (v : n → ℂ) : len (rot J t *ᵥ v) = len v := by
  refine len_unitary ?_ v
  have : (rot J t)ᴴ = rot J (-t) := by
    unfold rot; rw [← Matrix.exp_conjTranspose, conjTranspose_smul, h]; simp
  rw [this, ← rot_add, neg_add_cancel, rot_zero]
theorem commute_rot {X J : Matrix n n ℂ} (h : Commute X J) (t : ℝ) : Commute X (rot J t) := (h.smul_right t).exp_right
theorem rot_sum {J K : Matrix n n ℂ} (h : Commute J K) (t : ℝ) : rot (J + K) t = rot J t * rot K t := by
  unfold rot; rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left t).smul_right t)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem deriv_rot (J : Matrix n n ℂ) (t : ℝ) (i j : n) : HasDerivAt (fun u => rot J u i j) ((rot J t * J) i j) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) J t
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ := ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h
omit [Fintype n] in
theorem deriv_mulVec {M : ℝ → Matrix n m ℂ} {M' : Matrix n m ℂ} {u : ℝ → m → ℂ} {u' : m → ℂ} {r : ℝ}
    (hM : ∀ i j, HasDerivAt (fun r => M r i j) (M' i j) r) (hu : HasDerivAt u u' r) :
    HasDerivAt (fun r => M r *ᵥ u r) (M' *ᵥ u r + M r *ᵥ u') r := by
  refine hasDerivAt_pi.2 fun i => ?_
  have := HasDerivAt.fun_sum (u := univ) fun j _ => (hM i j).fun_mul (hasDerivAt_pi.1 hu j)
  simpa [mulVec, dotProduct, sum_add_distrib] using this
/-- A path whose speed is near J v stays near the rotation of its start. -/
theorem flow {J : Matrix n n ℂ} (hJ : Jᴴ = -J) {v v' : ℝ → n → ℂ} {c : ℝ} (hv : ∀ r, HasDerivAt v (v' r) r)
    (hc : ∀ r, len (J *ᵥ v r - v' r) ≤ c) (t : ℝ) : len (rot J t *ᵥ v 0 - v t) ≤ |t| * c := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n => ℂ)).symm
  have d (r : ℝ) : HasDerivAt (fun r => L (rot J (t - r) *ᵥ v r)) (L (-(rot J (t - r) *ᵥ (J *ᵥ v r - v' r)))) r := by
    have h := deriv_mulVec (M := fun r => rot J (t - r)) (M' := -(rot J (t - r) * J)) (r := r) (fun i j => by
      have := (deriv_rot J (t - r) i j).scomp r ((hasDerivAt_id r).const_sub t)
      rw [neg_smul, one_smul] at this; exact this) (hv r)
    have e : -(rot J (t - r) * J) *ᵥ v r + rot J (t - r) *ᵥ v' r = -(rot J (t - r) *ᵥ (J *ᵥ v r - v' r)) := by
      rw [mulVec_sub, neg_mulVec, mulVec_mulVec]; abel
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (e ▸ h)
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := c) (fun r _ => (d r).hasDerivWithinAt)
    (fun r _ => by
      have : ∀ w, ‖L w‖ = len w := fun w => (len_eq w).symm
      rw [this, len_neg, len_rot hJ]; exact hc r) (Set.mem_univ t) (Set.mem_univ 0)
  rw [← map_sub, sub_zero, sub_self, rot_zero, one_mulVec, zero_sub, norm_neg, mul_comm] at key
  exact (len_eq _).le.trans key
/-- Minkowski's inequality over outcomes. -/
theorem root_add (f g : O → n → ℂ) : √(∑ o, len (f o + g o) ^ 2) ≤ √(∑ o, len (f o) ^ 2) + √(∑ o, len (g o) ^ 2) := by
  have e (f : O → n → ℂ) : √(∑ o, len (f o) ^ 2) = len fun x : O × n => f x.1 x.2 := by
    simp only [len_sq]; rw [len, Fintype.sum_prod_type]
  rw [e, e, e]; exact len_add (fun x : O × n => f x.1 x.2) fun x => g x.1 x.2
end Quantum.Deep.Rot

namespace Quantum.Deep
open Classical Matrix Rot
theorem rotBasic : RotBasic := fun _ _ J _ _ t =>
  ⟨fun h => len_rot h t, rot_cancel J t, fun h => rot_sum h t, fun h => commute_rot h t⟩
theorem rotNear : RotNear := by
  intro n m _ _ J K I W g t hJ hK hW hg ω hω
  have on (r : ℝ) : On W (rot K r *ᵥ ω) := by
    let P : Matrix m m ℂ := diagonal fun i => if W i then 1 else 0
    have c : Commute P K := by
      ext i j
      rw [diagonal_mul, mul_diagonal]
      by_cases h : K i j = 0
      · simp [h]
      · simp [hW i j h]
    have p : P *ᵥ ω = ω := by
      ext i; rw [mulVec_diagonal]
      by_cases h : ω i = 0
      · simp [h]
      · simp [hω i h]
    intro i hi
    by_contra h
    rw [← p, mulVec_mulVec, ← (commute_rot c r).eq, ← mulVec_mulVec, mulVec_diagonal] at hi
    simp [h] at hi
  refine ⟨on t, ?_⟩
  have := flow hJ (v := fun r => I *ᵥ (rot K r *ᵥ ω)) (v' := fun r => I *ᵥ (K *ᵥ (rot K r *ᵥ ω))) (c := g * len ω)
    (fun r => by
      have h := deriv_mulVec (M := fun _ => I) (M' := 0) (fun i j => hasDerivAt_const r (I i j))
        (deriv_mulVec (deriv_rot K r) (hasDerivAt_const r ω))
      rw [zero_mulVec, zero_add, mulVec_zero, add_zero, ← (commute_rot (Commute.refl K) r).eq, ← mulVec_mulVec] at h
      exact h)
    (fun r => by
      have := hg _ (on r)
      rwa [len_rot hK, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this) t
  rwa [rot_zero, one_mulVec, ← mul_assoc] at this
end Quantum.Deep
