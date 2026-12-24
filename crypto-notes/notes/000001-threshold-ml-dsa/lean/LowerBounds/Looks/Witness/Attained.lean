import LowerBounds.Looks.Proof.JohnsonBest
import LowerBounds.FewVectors.Proof.Room
/-! # A sharing with exact sums attains the number `𝓕` -/
noncomputable section
namespace LowerBounds.Looks.Witness
open Finset
open scoped BigOperators InnerProductSpace

variable {N T : ℕ}

/-- The operator with the value `f j` on the `j`-th eigenspace. -/
def scale (N T : ℕ) (f : ℕ → ℝ) : Vec N T →L[ℝ] Vec N T := ∑ j ∈ orders N T, f j • (space N T j).starProjection

theorem scale_apply (f : ℕ → ℝ) (v : Vec N T) : scale N T f v = ∑ j ∈ orders N T, f j • (space N T j).starProjection v := by
  simp [scale]

theorem inner_proj (K : Submodule ℝ (Vec N T)) (v w : Vec N T) : ⟪K.starProjection v, K.starProjection w⟫_ℝ = ⟪K.starProjection v, w⟫_ℝ := by
  rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem v)]

theorem inner_scale (hT : 1 ≤ T) (hN : T ≤ N) (f f' : ℕ → ℝ) (v w : Vec N T) :
    ⟪scale N T f v, scale N T f' w⟫_ℝ = ∑ j ∈ orders N T, f j * f' j * ⟪(space N T j).starProjection v, w⟫_ℝ := by
  rw [scale_apply, scale_apply, sum_inner]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_sum, sum_eq_single_of_mem j hj fun j' hj' ne => by
    rw [real_inner_smul_left, real_inner_smul_right, inner_spaces hT hN hj hj' ne.symm (Submodule.starProjection_apply_mem ..)
      (Submodule.starProjection_apply_mem ..), mul_zero, mul_zero], real_inner_smul_left, real_inner_smul_right, inner_proj, mul_assoc]

theorem sum_proj (hT : 1 ≤ T) (hN : T ≤ N) (v : Vec N T) : ∑ j ∈ orders N T, (space N T j).starProjection v = v := by
  obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (space N T) v).1 ((spectrum_holds N T hT hN).2 ▸ Submodule.mem_top)
  exact sum_congr rfl fun j hj => proj_of_sum hT hN (w := fun j => w j) (fun j _ => (w j).2) hj

theorem norm_move (σ : Equiv.Perm (Fin N)) (v : Vec N T) : ‖move σ v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_move, ← norm_eq_sqrt_real_inner]

theorem proj_even {S S' : Sets N T} {i i' : Fin N} (hi : i ∈ S.1) (hi' : i' ∈ S'.1) (j : ℕ) :
    ‖(space N T j).starProjection (even S i)‖ = ‖(space N T j).starProjection (even S' i')‖ := by
  obtain ⟨σ, rfl, rfl⟩ := exists_smul_mem hi hi'
  have e : even S i = move σ (even (σ • S) (σ i)) := by ext U; simp [move, even, mem_smul, card_sdiff_smul]
  rw [e, proj_move, norm_move]

theorem proj_single (hT : 1 ≤ T) (hN : T ≤ N) {j : ℕ} (hj : j ∈ orders N T) (U : Sets N (T - 1)) :
    ‖(space N T j).starProjection (EuclideanSpace.single U 1)‖ ^ 2 = dim N j / N.choose (T - 1) := by
  have same : ∀ U' : Sets N (T - 1), ‖(space N T j).starProjection (EuclideanSpace.single U' 1)‖ =
      ‖(space N T j).starProjection (EuclideanSpace.single U 1)‖ := fun U' => by
    obtain ⟨σ, rfl, -⟩ := exists_smul (J := U) (J' := U) (K := U') (K' := U') (by simp)
    have e : (EuclideanSpace.single U 1 : Vec N T) = move σ (EuclideanSpace.single (σ • U) 1) := by
      ext V; simp [move]
    rw [e, proj_move, norm_move]
  have h := FewVectors.sum_proj (EuclideanSpace.basisFun (Sets N (T - 1)) ℝ) (space N T j)
  simp only [EuclideanSpace.basisFun_apply, same, sum_const, card_univ, card_sets, nsmul_eq_mul,
    (spectrum_holds N T hT hN).1 j hj] at h
  rw [← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]

theorem sum_even (hT : 1 ≤ T) (S : Sets N T) : ∑ i ∈ S.1, even S i = WithLp.toLp 2 fun _ => (1 : ℝ) := by
  ext U
  have : (#(S.1 \ U.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (level_mem hT S U)).1)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, even]
  rw [← sum_filter, sum_const, ← sdiff_eq_filter, nsmul_eq_mul, mul_one_div_cancel this]

/-- **Witness.** Some sharing with exact sums and no noise keeps 1, has a deviation of exactly 1 given each view, and gives each
value the variance `𝓕`. So the bound for exact sums is attained, and `𝓕` is the least factor. -/
theorem attained (N T : ℕ) (S₀ : Sets N T) (i₀ : Fin N) (h₀ : i₀ ∈ S₀.1) :
    ∃ X : Sharing (Vec N T) N T, (∀ S, X.miss S = 0) ∧ (∀ S U, X.noise S U = 0) ∧ X.Keeps 1 ∧
      (∀ U, Metric.infDist X.key (X.view U) = 1) ∧ (∀ S, ∀ i ∈ S.1, ‖X.value S i‖ ^ 2 = factor S₀ i₀) ∧ X.mean = factor S₀ i₀ := by
  have hT := one_le h₀
  have hN := le_parties S₀
  have n0 : (0 : ℝ) < N.choose (T - 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  set ν : ℕ → ℝ := fun j => ‖(space N T j).starProjection (even S₀ i₀)‖ with hν
  set R := ∑ j ∈ orders N T, √(dim N j) * ν j with hR
  have d0 : ∀ j ∈ orders N T, √(dim N j) = 0 → ν j = 0 := fun j hj h => by
    have : Module.finrank ℝ (space N T j) = 0 := by
      exact_mod_cast ((spectrum_holds N T hT hN).1 j hj).trans ((Real.sqrt_eq_zero (dim_nonneg hT hN hj)).1 h)
    exact norm_eq_zero.2 ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 this) _ (Submodule.starProjection_apply_mem ..))
  have R0 : 0 < R := by
    refine (sum_nonneg fun j _ => by positivity).lt_of_ne' fun h => ?_
    have z : ∀ j ∈ orders N T, ν j = 0 := fun j hj =>
      (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h j hj)).elim (d0 j hj) id
    have e : ∑ i ∈ S₀.1, even S₀ i = 0 := sum_eq_zero fun i hi => by
      rw [← sum_proj hT hN (even S₀ i)]
      exact sum_eq_zero fun j hj => norm_eq_zero.1 ((proj_even hi h₀ j).trans (z j hj))
    obtain ⟨U⟩ : Nonempty (Sets N (T - 1)) := Fintype.card_pos_iff.1 (by rw [card_sets]; exact_mod_cast n0)
    simpa using congrArg (fun v : Vec N T => v U) ((sum_even hT S₀).symm.trans e)
  set g : ℕ → ℝ := fun j => √(N.choose (T - 1) / R * (ν j / √(dim N j))) with hg
  have g2 : ∀ j, g j * g j = N.choose (T - 1) / R * (ν j / √(dim N j)) := fun j => Real.mul_self_sqrt (by positivity)
  have g0 : ∀ j ∈ orders N T, g j = 0 → ν j = 0 := fun j hj h => by
    have := g2 j
    rw [h, zero_mul, eq_comm, mul_eq_zero, div_eq_zero_iff (a := ν j)] at this
    exact (this.resolve_left (by positivity)).elim id (d0 j hj)
  set ψ : Sets N (T - 1) → Vec N T := fun U => scale N T g (EuclideanSpace.single U 1) with hψ
  set L := scale N T fun j => (g j)⁻¹ with hL
  have prod : ∀ (S : Sets N T), ∀ i ∈ S.1, ∀ U, ⟪L (even S i), ψ U⟫_ℝ = even S i U := fun S i hi U => by
    rw [inner_scale hT hN, sum_congr rfl (g := fun j => ⟪(space N T j).starProjection (even S i), EuclideanSpace.single U 1⟫_ℝ)
      fun j hj => ?_, ← sum_inner, sum_proj hT hN, EuclideanSpace.inner_single_right]
    · simp
    by_cases h : g j = 0
    · simp [norm_eq_zero.1 ((proj_even hi h₀ j).trans (g0 j hj h))]
    · rw [inv_mul_cancel₀ h, one_mul]
  have unit : ∀ U, ⟪ψ U, ψ U⟫_ℝ = 1 := fun U => by
    rw [inner_scale hT hN, sum_congr rfl (g := fun j => √(dim N j) * ν j / R) fun j hj => ?_, ← sum_div, div_self R0.ne']
    rw [← inner_proj, real_inner_self_eq_norm_sq, proj_single hT hN hj, g2]
    by_cases h : √(dim N j) = 0
    · simp [h]
    · conv_lhs => rw [← Real.mul_self_sqrt (dim_nonneg hT hN hj), Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      field_simp
  have size : ∀ (S : Sets N T), ∀ i ∈ S.1, ‖L (even S i)‖ ^ 2 = factor S₀ i₀ := fun S i hi => by
    rw [← real_inner_self_eq_norm_sq, inner_scale hT hN, sum_congr rfl (g := fun j => √(dim N j) * ν j * (R / N.choose (T - 1)))
      fun j hj => ?_, ← sum_mul, factor]
    · ring
    rw [← inner_proj, real_inner_self_eq_norm_sq, proj_even hi h₀, ← mul_inv, g2]
    by_cases h : ν j = 0
    · simp [show ‖(space N T j).starProjection (even S₀ i₀)‖ = 0 from h, h]
    · have := mt (d0 j hj) h
      change _ * ν j ^ 2 = _
      field_simp
  have key : ∀ U, ⟪L (WithLp.toLp 2 fun _ => (1 : ℝ)), ψ U⟫_ℝ = 1 := fun U => by
    rw [← sum_even hT S₀, map_sum, sum_inner, sum_congr rfl fun i hi => prod S₀ i hi U]
    simpa using congrArg (fun v : Vec N T => v U) (sum_even hT S₀)
  have far : ∀ U, ∀ w ∈ (ℝ ∙ ψ U)ᗮ, 1 ≤ ‖L (WithLp.toLp 2 fun _ => (1 : ℝ)) - w‖ := fun U w hw => by
    have := real_inner_le_norm (L (WithLp.toLp 2 fun _ => (1 : ℝ)) - w) (ψ U)
    rwa [inner_sub_left, key, Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw, sub_zero, norm_eq_sqrt_real_inner (ψ U), unit,
      Real.sqrt_one, mul_one] at this
  let X : Sharing (Vec N T) N T :=
    { key := L (WithLp.toLp 2 fun _ => (1 : ℝ)), view := fun U => (ℝ ∙ ψ U)ᗮ, value := fun S i => L (even S i), noise := fun _ _ => 0
      value_seen := fun S U i hi hU => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rw [prod S i hi]; simp [even, hU])
      fresh_secrets := fun _ _ => by simp
      fresh_looks := fun _ _ _ _ => by simp }
  have miss : ∀ S, X.miss S = 0 := fun S => by rw [Sharing.miss, ← map_sum, sum_even hT, sub_self]
  refine ⟨X, miss, fun _ _ => rfl, fun U w hw => far U w ?_, fun U => le_antisymm ?_ ?_, size, ?_⟩
  · refine sup_le (le_refl (X.view U)) (Submodule.span_le.2 ?_) hw
    rintro _ ⟨S, rfl⟩
    simp [miss, X]
  · have m : X.key - ψ U ∈ X.view U := Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rw [inner_sub_left, key, unit, sub_self])
    have := Metric.infDist_le_dist_of_mem (x := X.key) m
    rwa [dist_eq_norm, sub_sub_cancel, norm_eq_sqrt_real_inner, unit, Real.sqrt_one] at this
  · exact (Metric.le_infDist ⟨0, (X.view U).zero_mem⟩).2 fun w hw => by rw [dist_eq_norm]; exact far U w hw
  · exact (expect_congr rfl fun p hp => size p.1 p.2 (mem_filter.1 hp).2).trans (expect_const ⟨(S₀, i₀), by simpa using h₀⟩ _)

end LowerBounds.Looks.Witness
