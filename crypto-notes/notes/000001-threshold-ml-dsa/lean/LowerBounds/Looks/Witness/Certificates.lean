import LowerBounds.Looks.Witness.Attained
import LowerBounds.Looks.Proof.FoldFigures
/-! # Conditions of the bound under looks that cannot be dropped -/
noncomputable section
namespace LowerBounds.Looks.Witness
open Finset
open scoped BigOperators InnerProductSpace

variable {N T : ℕ}

/-- With precise looks the value of `g` comes near `A²`. -/
theorem exists_precision {g : ℕ → ℝ} {F : ℝ} (h : F < (∑ t ∈ levels N T, g t) ^ 2) :
    ∃ π : ℝ, 0 < π ∧ F < 1 ^ 2 * bound N T g fun t => 1 ^ 2 * sets N T t * π := by
  set G := ∑ t ∈ levels N T, g t ^ 2 / sets N T t
  have G0 : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have d := sub_pos.2 h
  refine ⟨(G + 1) / ((∑ t ∈ levels N T, g t) ^ 2 - F), by positivity, ?_⟩
  have e : ∑ t ∈ levels N T, g t ^ 2 / (1 ^ 2 * sets N T t * ((G + 1) / ((∑ t ∈ levels N T, g t) ^ 2 - F))) =
      G / (G + 1) * ((∑ t ∈ levels N T, g t) ^ 2 - F) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, sum_mul]
    exact sum_congr rfl fun t _ => by rw [one_pow, one_mul, ← div_div, div_div_eq_mul_div, mul_div_assoc]
  have : G / (G + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one G)
  rw [bound, e]
  nlinarith

/-- A vector `u` with `A² > 𝓕` claims more than the sharing that attains `𝓕` has. -/
theorem beyond {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) {u : ℕ → Vec N T} (h : factor S i < (∑ t ∈ levels N T, gain u S i t) ^ 2) :
    ∃ (X : Sharing (Vec N T) N T) (π : ℕ → ℝ), (∀ t ∈ levels N T, 0 < π t ∧ X.blur t ≤ 1 / π t) ∧ X.Keeps 1 ∧
      X.mean < 1 ^ 2 * bound N T (gain u S i) fun t => 1 ^ 2 * sets N T t * π t := by
  obtain ⟨X, -, h1, h2, -, -, h3⟩ := attained N T S i hi
  obtain ⟨π, h4, h5⟩ := exists_precision h
  exact ⟨X, fun _ => π, fun t _ => ⟨h4, by simp [Sharing.blur, h1, h4.le]⟩, h2, h3 ▸ h5⟩

/-- **Control.** At 17 of 25, vectors of length up to 1.01 in the eigenspaces meet every other premise of the bound under
looks and break it. -/
theorem control_long (S : Sets 25 17) (i : Fin 25) (hi : i ∈ S.1) :
    ∃ (X : Sharing (Vec 25 17) 25 17) (π : ℕ → ℝ) (u : ℕ → Vec 25 17),
      (∀ t ∈ levels 25 17, 0 < π t ∧ X.blur t ≤ 1 / π t) ∧ X.Keeps 1 ∧ (∀ j ∈ orders 25 17, u j ∈ space 25 17 j ∧ ‖u j‖ ≤ 1.01) ∧
        X.mean < 1 ^ 2 * bound 25 17 (gain u S i) fun t => 1 ^ 2 * sets 25 17 t * π t := by
  obtain ⟨hu, hA, -⟩ := best_holds 25 17 S S i i hi hi
  generalize (fun j => ‖(space 25 17 j).starProjection (even S i)‖⁻¹ • (space 25 17 j).starProjection (even S i)) = u at hu hA
  have e : dual (fun j => (1.01 : ℝ) • u j) = (1.01 : ℝ) • dual u := by
    rw [dual, dual, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  obtain ⟨X, π, h1, h2, h3⟩ := beyond hi (u := fun j => (1.01 : ℝ) • u j) (by
    rw [sum_gain _ hi, e, real_inner_smul_left, ← sum_gain _ hi, mul_pow, hA]
    nlinarith [(factor_seventeen hi).1])
  refine ⟨X, π, _, h1, h2, fun j hj => ⟨Submodule.smul_mem _ _ (hu j hj).1, ?_⟩, h3⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (hu j hj).2

/-- **Control.** At 17 of 25, vectors of length at most 1 that need not lie in the eigenspaces meet every other premise of the
bound under looks and break it. -/
theorem control_space (S : Sets 25 17) (i : Fin 25) (hi : i ∈ S.1) :
    ∃ (X : Sharing (Vec 25 17) 25 17) (π : ℕ → ℝ) (u : ℕ → Vec 25 17),
      (∀ t ∈ levels 25 17, 0 < π t ∧ X.blur t ≤ 1 / π t) ∧ X.Keeps 1 ∧ (∀ j ∈ orders 25 17, ‖u j‖ ≤ 1) ∧
        X.mean < 1 ^ 2 * bound 25 17 (gain u S i) fun t => 1 ^ 2 * sets 25 17 t * π t := by
  have big : 3 ≤ ‖even S i‖ ^ 2 := by
    have e := sum_kinds hi fun a c => if a then 0 else (1 / ((c + 1 : ℕ) : ℝ)) ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, sum_congr rfl fun U _ => ?_, e]
    · norm_num [sum_range_succ, Nat.choose]
    · by_cases h : i ∈ U.1 <;> simp [even, h, (cards hi U).2.2.2]
  have one : 1 ≤ (∑ j ∈ orders 25 17, √(dim 25 j / Nat.choose 25 (17 - 1))) ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _)
    have n : (0 : ℝ) < Nat.choose 25 (17 - 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    rw [sum_congr rfl fun j hj => Real.sq_sqrt (div_nonneg (dim_nonneg (by omega) (by omega) hj) n.le), ← sum_div,
      sum_dim (by omega) (by omega), div_self n.ne']
  have a0 : ‖even S i‖ ≠ 0 := fun h => by rw [h] at big; norm_num at big
  obtain ⟨X, π, h1, h2, h3⟩ := beyond hi (u := fun _ => ‖even S i‖⁻¹ • even S i) (by
    rw [sum_gain _ hi, dual, ← sum_smul, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow,
      show ‖even S i‖⁻¹ * ‖even S i‖ ^ 2 = ‖even S i‖ by field_simp]
    nlinarith [(factor_seventeen hi).2])
  refine ⟨X, π, _, h1, h2, fun j _ => ?_, h3⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ a0]

/-- The entry of the even split at any set `J`. -/
def split (S : Sets N T) (i : Fin N) (J : Finset (Fin N)) : ℝ := if i ∉ J then 1 / (#(S.1 \ J) : ℝ) else 0

/-- **Control.** The bound is on the mean. For each set `S₀`, some sharing with no noise keeps 1 and gives each member of `S₀` a
value of variance 1, while `𝓕` is 2.21 at 17 of 25. -/
theorem control_favoured (N T : ℕ) (hT : 1 ≤ T) (S₀ : Sets N T) :
    ∃ X : Sharing (EuclideanSpace ℝ (Fin N ⊕ Sets N (T - 1))) N T, (∀ S U, X.noise S U = 0) ∧ (∀ S U, X.miss S ∈ X.view U) ∧
      X.Keeps 1 ∧ ∀ i ∈ S₀.1, ‖X.value S₀ i‖ ^ 2 = 1 := by
  let t : Sets N (T - 1) → ℝ := fun U => #(S₀.1 \ U.1)
  have t1 : ∀ U, 1 ≤ t U := fun U => Nat.one_le_cast.2 (mem_Icc.1 (level_mem hT S₀ U)).1
  let ψ : Sets N (T - 1) → EuclideanSpace ℝ (Fin N ⊕ Sets N (T - 1)) := fun U => WithLp.toLp 2
    (Sum.elim (fun k => if k ∈ S₀.1 \ U.1 then 1 / t U else 0) fun V => if V = U then √(1 - 1 / t U) else 0)
  let x : Sets N T → Fin N → EuclideanSpace ℝ (Fin N ⊕ Sets N (T - 1)) := fun S i => WithLp.toLp 2
    (Sum.elim (fun k => if k ∈ S₀.1 then split S i (S₀.1.erase k) else 0) fun U =>
      (split S i U.1 - (∑ k ∈ S₀.1 \ U.1, split S i (S₀.1.erase k)) / t U) / √(1 - 1 / t U))
  have pair : ∀ (v : EuclideanSpace ℝ (Fin N ⊕ Sets N (T - 1))) U,
      ⟪v, ψ U⟫_ℝ = (∑ k ∈ S₀.1 \ U.1, v (.inl k)) / t U + √(1 - 1 / t U) * v (.inr U) := fun v U => by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, ψ, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, if_true, Fintype.sum_ite_mem, ← mul_sum]
    ring
  have prod : ∀ S i U, ⟪x S i, ψ U⟫_ℝ = split S i U.1 := fun S i U => by
    rw [pair, sum_congr rfl (g := fun k => split S i (S₀.1.erase k)) fun k hk => by simp [x, (mem_sdiff.1 hk).1]]
    simp only [x, Sum.elim_inr]
    by_cases h : √(1 - 1 / t U) = 0
    · have one : t U = 1 := by
        have := Real.sqrt_eq_zero'.1 h
        rw [sub_nonpos, le_div_iff₀ (by linarith [t1 U]), one_mul] at this
        exact le_antisymm this (t1 U)
      obtain ⟨k, hk⟩ := card_eq_one.1 (Nat.cast_eq_one.1 one)
      have mem : k ∈ S₀.1 \ U.1 := hk ▸ mem_singleton_self k
      have : S₀.1.erase k = U.1 := eq_of_subset_of_card_le (fun a ha => by_contra fun h' =>
        (mem_erase.1 ha).1 (mem_singleton.1 (hk ▸ mem_sdiff.2 ⟨(mem_erase.1 ha).2, h'⟩)))
        (by rw [card_erase_of_mem (mem_sdiff.1 mem).1, U.2, S₀.2])
      rw [h, hk, sum_singleton, one, this]
      simp
    · field_simp
      ring
  have unit : ∀ U, ⟪ψ U, ψ U⟫_ℝ = 1 := fun U => by
    have := t1 U
    rw [pair, sum_congr rfl (g := fun _ => 1 / t U) fun k hk => by simp only [ψ, Sum.elim_inl, if_pos hk], sum_const, nsmul_eq_mul]
    simp only [ψ, Sum.elim_inr, if_true]
    rw [Real.mul_self_sqrt (sub_nonneg.2 ((div_le_one (by linarith)).2 this))]
    change t U * _ / _ + _ = _
    field_simp
    ring
  have total : ∀ (S : Sets N T) U, ⟪∑ i ∈ S.1, x S i, ψ U⟫_ℝ = 1 := fun S U => by
    simpa [sum_inner, prod, split, even] using congrArg (fun v : Vec N T => v U) (sum_even hT S)
  let X : Sharing (EuclideanSpace ℝ (Fin N ⊕ Sets N (T - 1))) N T :=
    { key := ∑ i ∈ S₀.1, x S₀ i, view := fun U => (ℝ ∙ ψ U)ᗮ, value := x, noise := fun _ _ => 0
      value_seen := fun S U i _ hU => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rw [prod]; simp [split, hU])
      fresh_secrets := fun _ _ => by simp
      fresh_looks := fun _ _ _ _ => by simp }
  have miss : ∀ S U, X.miss S ∈ X.view U := fun S U =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rw [Sharing.miss, inner_sub_left, total, total, sub_self])
  refine ⟨X, fun _ _ => rfl, miss, fun U w hw => ?_, fun i hi => ?_⟩
  · have hw : w ∈ X.view U := sup_le (le_refl (X.view U)) (Submodule.span_le.2 (by
      rintro _ ⟨S, rfl⟩
      simpa [X] using miss S U)) hw
    have := real_inner_le_norm (X.key - w) (ψ U)
    rwa [inner_sub_left, total, Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw, sub_zero, norm_eq_sqrt_real_inner (ψ U), unit,
      Real.sqrt_one, mul_one] at this
  · have own : ∀ k ∈ S₀.1, split S₀ i (S₀.1.erase k) = if k = i then 1 else 0 := fun k hk => by
      by_cases h : k = i
      · simp [split, h, sdiff_erase_self hi]
      · simp [split, h, hi, Ne.symm h]
    have e : X.value S₀ i = EuclideanSpace.single (.inl i) 1 := by
      ext (k | U)
      · by_cases h : k ∈ S₀.1
        · simp [X, x, h, own k h]
        · simp [X, x, h, show k ≠ i from fun e => h (e ▸ hi)]
      · have : ∑ k ∈ S₀.1 \ U.1, split S₀ i (S₀.1.erase k) = if i ∉ U.1 then 1 else 0 := by
          rw [sum_congr rfl fun k hk => own k (mem_sdiff.1 hk).1]
          simp [hi]
        simp only [X, x, Sum.elim_inr, this]
        by_cases h : i ∈ U.1 <;> simp [split, h, t]
    simp [e]

end LowerBounds.Looks.Witness
