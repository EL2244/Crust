import LowerBounds.Looks.Proof.JohnsonForm
/-! # The certificate along the projections of the even split -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped InnerProductSpace

variable {N T : ℕ}

theorem sum_gain (u : ℕ → Vec N T) {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) :
    ∑ t ∈ levels N T, gain u S i t = ⟪dual u, even S i⟫_ℝ := by
  simp only [gain_eq]
  rw [sum_comm, PiLp.inner_apply]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, sum_eq_single_of_mem _ (level_mem (one_le hi) S U) fun t _ ne => if_neg fun h => ne h.2.symm]
  simp [even, mul_comm]

/-- A vector, read through a permutation of the parties. -/
def move (σ : Equiv.Perm (Fin N)) (v : Vec N T) : Vec N T := WithLp.toLp 2 fun U => v (σ • U)

theorem inner_move (σ : Equiv.Perm (Fin N)) (v w : Vec N T) : ⟪move σ v, move σ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp (MulAction.toPerm σ) fun U => ⟪v U, w U⟫_ℝ]
  rfl

theorem move_mem (σ : Equiv.Perm (Fin N)) {j : ℕ} {v : Vec N T} (hv : v ∈ space N T j) : move σ v ∈ space N T j :=
  mem_space.2 fun U => by
    refine Eq.trans ?_ (mem_space.1 hv (σ • U))
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (MulAction.toPerm σ) fun U' => if #((σ • U).1 \ U'.1) = 1 then v U' else 0]
    exact sum_congr rfl fun U' _ => by rw [MulAction.toPerm_apply, card_sdiff_smul]; rfl

theorem proj_move (σ : Equiv.Perm (Fin N)) (j : ℕ) (v : Vec N T) :
    (space N T j).starProjection (move σ v) = move σ ((space N T j).starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (move_mem σ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  have e : w = move σ (move σ⁻¹ w) := by ext U; simp [move]
  have e' : move σ v - move σ ((space N T j).starProjection v) = move σ (v - (space N T j).starProjection v) := by
    ext U; simp [move]
  rw [e, e', inner_move]
  exact Submodule.starProjection_inner_eq_zero _ _ (move_mem _ hw)

theorem factor_eq {S S' : Sets N T} {i i' : Fin N} (hi : i ∈ S.1) (hi' : i' ∈ S'.1) : factor S i = factor S' i' := by
  obtain ⟨σ, rfl, rfl⟩ := exists_smul_mem hi hi'
  have e : even S i = move σ (even (σ • S) (σ i)) := by
    ext U; simp [move, even, mem_smul, card_sdiff_smul]
  have n : ∀ v : Vec N T, ‖move σ v‖ = ‖v‖ := fun v => by
    rw [norm_eq_sqrt_real_inner, inner_move, ← norm_eq_sqrt_real_inner]
  simp only [factor, e, proj_move, n]

theorem best_holds : ClaimBest := fun N T S S' i i' hi hi' => by
  intro u
  refine ⟨fun j _ => ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), ?_⟩, ?_, factor_eq hi hi'⟩
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  · have pos : (0 : ℝ) ≤ N.choose (T - 1) := Nat.cast_nonneg _
    rw [sum_gain u hi, dual, sum_inner, factor, ← Real.sq_sqrt pos, ← div_pow, sum_div, Real.sq_sqrt pos]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have a : ⟪(space N T j).starProjection (even S i), even S i⟫_ℝ = ‖(space N T j).starProjection (even S i)‖ ^ 2 := by
      have := Submodule.starProjection_inner_eq_zero (K := space N T j) (even S i) _ (Submodule.starProjection_apply_mem _ (even S i))
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at this
      linarith
    rw [real_inner_smul_left, real_inner_smul_left, a, Real.sqrt_div' _ pos]
    by_cases z : ‖(space N T j).starProjection (even S i)‖ = 0
    · simp [z]
    · field_simp

/-- A split of a vector along the eigenspaces gives its projections. -/
theorem proj_of_sum (hT : 1 ≤ T) (hN : T ≤ N) {w : ℕ → Vec N T} (hw : ∀ j ∈ orders N T, w j ∈ space N T j) {j : ℕ}
    (hj : j ∈ orders N T) : (space N T j).starProjection (∑ j ∈ orders N T, w j) = w j := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hw j hj) fun v hv => ?_
  rw [inner_sub_left, sum_inner, sum_eq_single_of_mem j hj fun j' hj' ne => inner_spaces hT hN hj' hj ne (hw j' hj') hv, sub_self]

end LowerBounds.Looks
