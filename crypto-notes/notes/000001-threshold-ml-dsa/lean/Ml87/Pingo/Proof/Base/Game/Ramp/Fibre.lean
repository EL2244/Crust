import Ml87.Glaze.Common.Tools.LatticeImage
import Ml87.Glaze.JointTest.Proof.NonceNormal
import Ml87.Pingo.Proof.Base.Common.Tools.LatticeSplit
-- A copy of `Pingo.Game.Ramp.Fibre`, cut to what is used here.
/-! Gaussian weights on the integer vectors with a given sum. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Matrix Common Common.Lattice Common.Gauss
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- The lattice sum lies in a band that reads only the diagonal of the precision. -/
theorem near_fin {d : ℝ} (d0 : 0 < d) (d1 : delta d ≤ 1) : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), PD P → (∀ i, P i i ≤ 1 / d ^ 2) →
    ∃ K : ℝ≥0∞, ∀ c, K * .ofReal (1 - delta d) ^ n ≤ lattice P c ∧ lattice P c ≤ K * .ofReal (1 + delta d) ^ n
  | 0, P, _, _ => ⟨1, fun c => by simp [lattice, form, dotProduct]⟩
  | n + 1, P, hP, hB => by
    have he : form P (Fin.cons 1 0) = P 0 0 := by simp [form, dotProduct, mulVec, Fin.sum_univ_succ]
    have h0 : 0 < P 0 0 := he ▸ hP.pos _ fun h => one_ne_zero (congrFun h 0)
    have hq : 0 < √(P 0 0) := Real.sqrt_pos.mpr h0
    have hrs : d ≤ (√(P 0 0))⁻¹ := by
      rw [le_inv_comm₀ d0 hq, ← sq_le_sq₀ hq.le (by positivity), Real.sq_sqrt h0.le, inv_pow]
      simpa [one_div] using hB 0
    obtain ⟨K, hK⟩ := near_fin d0 d1 n (schur P)
      ⟨IsSymm.ext fun i j => by rw [schur, schur, hP.symm.apply i.succ j.succ, hP.symm.apply 0 j.succ,
          hP.symm.apply i.succ 0, mul_comm],
        fun y hy => by
          have := hP.pos (Fin.cons (-((∑ j, P 0 j.succ * y j) / P 0 0)) y)
            fun h => hy (funext fun i => congrFun h i.succ)
          simpa [form_cons hP.symm h0.ne'] using this⟩
      fun i => by
        have : 0 ≤ P i.succ 0 * P 0 i.succ / P 0 0 := by
          rw [hP.symm.apply 0 i.succ]; exact div_nonneg (mul_self_nonneg _) h0.le
        rw [schur]; linarith [hB i.succ]
    have hw : 0 ≤ (√(P 0 0))⁻¹ * √(2 * Real.pi) := by positivity
    refine ⟨.ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi)) * K, fun c => ?_⟩
    obtain ⟨u, hu⟩ := lattice_succ hP.symm h0 c
    have ht := fun y => theta_mem d0 hrs (u y)
    rw [pow_succ', pow_succ', mul_mul_mul_comm, mul_mul_mul_comm _ K, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hw, hu]
    constructor
    · refine (mul_le_mul' le_rfl (hK fun i => c i.succ).1).trans ?_
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (ht y).1) le_rfl
    · refine le_trans ?_ (mul_le_mul' le_rfl (hK fun i => c i.succ).2)
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (ht y).2) le_rfl
theorem near {d : ℝ} (d0 : 0 < d) (d1 : delta d ≤ 1) {P : Matrix ι ι ℝ} (hP : PD P) (hB : ∀ i, P i i ≤ 1 / d ^ 2) :
    ∃ K : ℝ≥0∞, ∀ c, K * .ofReal (1 - delta d) ^ Fintype.card ι ≤ lattice P c ∧
      lattice P c ≤ K * .ofReal (1 + delta d) ^ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨K, h⟩ := near_fin d0 d1 _ (P.submatrix e e) (hP.submatrix e) fun i => hB _
  exact ⟨K, fun c => lattice_equiv e P c ▸ h _⟩

/-- The map from all coordinates but `j` to the vectors with the sum zero. -/
def plane (j : ι) : Matrix ι {i // i ≠ j} ℝ := fun i k => if i = j then -1 else if i = k then 1 else 0
theorem plane_at (j : ι) (z : {i // i ≠ j} → ℝ) : (plane j *ᵥ z) j = -∑ k, z k := by simp [plane, mulVec, dotProduct]
theorem plane_off {j : ι} (z : {i // i ≠ j} → ℝ) (k : {i // i ≠ j}) : (plane j *ᵥ z) k = z k := by
  simp [plane, mulVec, dotProduct, k.2, Subtype.val_inj]
theorem sum_plane (j : ι) (z : {i // i ≠ j} → ℝ) : ∑ i, (plane j *ᵥ z) i = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, plane_at]; simp [plane_off]

/-- Let the all-ones vector be an eigenvector of a precision with no negative entry. Then the weights with the sum `S` add up to a
Gaussian weight in `S`, within a band. -/
theorem fibre [Nonempty ι] {Θ : Matrix ι ι ℝ} {l d : ℝ} (hP : PD Θ) (one : Θ *ᵥ 1 = l • 1) (pos : ∀ i k, 0 ≤ Θ i k)
    (d0 : 0 < d) (d1 : delta d ≤ 1) (diag : ∀ i, 2 * Θ i i ≤ 1 / d ^ 2) :
    ∃ K : ℝ≥0∞, ∀ (μ : ι → ℝ) (S : ℤ), ∃ L, K * .ofReal (1 - delta d) ^ (Fintype.card ι - 1) ≤ L ∧
      L ≤ K * .ofReal (1 + delta d) ^ (Fintype.card ι - 1) ∧ ∑' p : ι → ℤ, wt Θ μ p * ind (∑ i, p i = S) =
        .ofReal (Real.exp (-(l / Fintype.card ι * (S - ∑ i, μ i) ^ 2) / 2)) * L := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have H0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have pd : PD ((plane j)ᵀ * Θ * plane j) := ⟨by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.symm.eq, Matrix.mul_assoc], fun x hx => by
      rw [← form_mulVec]
      exact hP.pos _ fun h => hx (funext fun k => (plane_off x k).symm.trans (congrFun h k))⟩
  obtain ⟨K, hK⟩ := near d0 d1 pd fun k => by
    have e : ((plane j)ᵀ * Θ * plane j) k k = Θ k k - Θ k j - Θ j k + Θ j j := by
      have c (f : ι → ℝ) : ∑ i, f i * plane j i k = f k - f j := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ j, sum_eq_single k (fun b _ hb => by simp [plane, b.2, Subtype.val_inj, hb]) (by simp)]
        simp [plane, k.2]; ring
      simp only [mul_apply, transpose_apply, c, mul_comm (plane j _ k)]
      ring
    linarith [pos k j, pos j k, diag k, diag j]
  rw [show Fintype.card {i // i ≠ j} = Fintype.card ι - 1 by simp] at hK
  refine ⟨K, fun μ S => ?_⟩
  set t := (S - ∑ i, μ i) / Fintype.card ι with ht
  refine ⟨_, (hK fun k => μ k + t).1, (hK _).2, ?_⟩
  rw [← (Equiv.funSplitAt j ℤ).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm, lattice, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have sum (a : ℤ) : ∑ i, (Equiv.funSplitAt j ℤ).symm (a, x) i = a + ∑ k, x k := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    simp [Equiv.funSplitAt, Equiv.piSplitAt, fun k : {i // i ≠ j} => k.2]
  rw [tsum_eq_single (S - ∑ k, x k) fun a ha => by rw [sum, ind_neg (by omega), mul_zero], sum, ind_pos (by ring), mul_one, wt,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← form_mulVec]
  set z : {i // i ≠ j} → ℝ := fun k => x k - (μ k + t) with hz
  have e : (fun i => (((Equiv.funSplitAt j ℤ).symm (S - ∑ k, x k, x) i : ℤ) : ℝ) - μ i) = plane j *ᵥ z + t • 1 := by
    funext i
    by_cases h : i = j
    · subst h
      have c : (Fintype.card {k // k ≠ i} : ℝ) = Fintype.card ι - 1 := by
        rw [show Fintype.card {k // k ≠ i} = Fintype.card ι - 1 by simp, Nat.cast_pred Fintype.card_pos]
      have s : (S : ℝ) = Fintype.card ι * t + ∑ i, μ i := by rw [ht]; field_simp; ring
      rw [Fintype.sum_eq_add_sum_subtype_ne μ i] at s
      simp only [Pi.add_apply, plane_at, hz, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, c]
      simp [Equiv.funSplitAt, Equiv.piSplitAt, s]; ring
    · have : (plane j *ᵥ z) i = z ⟨i, h⟩ := plane_off z ⟨i, h⟩
      rw [Pi.add_apply, this, hz]
      simp [Equiv.funSplitAt, Equiv.piSplitAt, h]; ring
  have z0 : (plane j *ᵥ z) ⬝ᵥ 1 = 0 := by simpa [dotProduct] using sum_plane j z
  have f : form Θ (plane j *ᵥ z + t • 1) = l / Fintype.card ι * (S - ∑ i, μ i) ^ 2 + form Θ (plane j *ᵥ z) := by
    rw [form, form, mulVec_add, mulVec_smul, one, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dot_symm hP.symm 1, one]
    simp only [dotProduct_smul, smul_dotProduct, z0, smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [show (1 : ι → ℝ) ⬝ᵥ 1 = Fintype.card ι by simp [dotProduct], ht]
    field_simp; ring
  rw [e, f]
  congr 2; ring
end Pingo.Game.Ramp
