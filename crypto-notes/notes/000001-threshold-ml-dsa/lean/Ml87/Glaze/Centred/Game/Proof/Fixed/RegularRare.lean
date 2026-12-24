import Ml87.Glaze.Centred.Game.Proof.Fixed.KeyPart
import Ml87.Glaze.Common.Tools.Subgaussian
-- A copy of `Glaze.Centred.Game.Proof.Fixed.RegularRare` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: draws of `n₀` that are not regular are rare -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open Classical Finset Real Matrix Common.Subgaussian
open scoped ENNReal RealInnerProductSpace

/-- An orthonormal basis of the range of `X` bounds the inner products with that range. -/
theorem exists_frame {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) : ∃ r ≤ m, ∃ e : Fin r → Fin d → ℝ,
    (∀ k l, ∑ i, e k i * e l i = if k = l then 1 else 0) ∧
    ∀ v (y : Fin d → ℝ), (∑ i, (X *ᵥ v) i * y i) ^ 2 ≤ (∑ k, (∑ i, e k i * y i) ^ 2) * ∑ i, (X *ᵥ v) i ^ 2 := by
  let V := LinearMap.range (toEuclideanLin X)
  let b := stdOrthonormalBasis ℝ V
  have dot (u w : Vec d) : ⟪u, w⟫ = ∑ i, u i * w i := by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin, fun k => (b k : Vec d), fun k l => ?_, fun v y => ?_⟩
  · rw [← dot]; exact orthonormal_iff_ite.1 b.orthonormal k l
  · let w : V := ⟨toEuclideanLin X (WithLp.toLp 2 v), _, rfl⟩
    have e : ∑ i, (X *ᵥ v) i * y i = ∑ k, (∑ i, (b k : Vec d) i * y i) * ⟪b k, w⟫ := by
      refine (dot w (WithLp.toLp 2 y)).symm.trans ?_
      nth_rewrite 1 [← b.sum_repr' w]
      rw [Submodule.coe_sum, sum_inner]
      exact sum_congr rfl fun k _ => by rw [Submodule.coe_smul, real_inner_smul_left, dot, mul_comm]
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (congrArg _ ?_)
    rw [b.sum_sq_inner_right]
    exact EuclideanSpace.real_norm_sq_eq (w : Vec d)

theorem proxy_gaussVec {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) : Proxy (gaussVec s) (fun n i => n i / s i) 1 := fun a => by
  rw [show gaussVec s = Subgaussian.pi fun i => gauss (s i) from PMF.ext fun z => indep_apply _ z]
  simp_rw [ofReal_exp_sum]
  rw [mean_pi_prod (fun i => gauss (s i)) fun i (b : ℤ) => .ofReal (exp (a i * (b / s i))), mul_sum, sum_div, ofReal_exp_sum]
  refine prod_le_prod' fun i _ => le_of_eq_of_le ?_ ((proxy_gauss (hs i) (a i / s i)).trans_eq ?_)
  · simp only [div_mul_eq_mul_div, mul_div_assoc]
  · have := (hs i).ne'
    congr 3; field_simp

theorem regularRare : RegularRare := by
  intro ρ row x
  have pos (i) : 0 < ρ.devs i := lt_of_lt_of_le (by norm_num) (devs_ge row i)
  obtain ⟨r, hr, e, he, frame⟩ := exists_frame (diagonal (fun i => (ρ.devs i)⁻¹) * (ρ.checked x 0).matrix)
  let f (n : Nonce) : ℝ := ∑ k, (∑ i, e k i * (n i / ρ.devs i)) ^ 2
  have q := (proxy_gaussVec pos).quad (e := e) (fun k l => by convert he k l) (μ := fun _ => 3 / 4) (fun _ => by norm_num) fun _ => by norm_num
  have h2 : (√(1 - 1 * (3 / 4)) : ℝ)⁻¹ = 2 := by rw [show (1 - 1 * (3 / 4) : ℝ) = 2⁻¹ ^ 2 by norm_num, sqrt_sq (by norm_num), inv_inv]
  have hf (n) : ∑ k, 3 / 4 * (∑ i, e k i * (n i / ρ.devs i)) ^ 2 / 2 = 3 / 8 * f n := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [h2, hf, prod_const, card_univ, Fintype.card_fin] at q
  rw [← mean_ind]
  refine le_trans (mean_mono _ fun n _ => ?_) ((markov _ f (t := 3 / 8) (by norm_num) (30 ^ 2)).trans ((mul_le_mul_right q _).trans ?_))
  · split_ifs with h
    · refine (if_neg (not_not.2 fun v => ?_)).le
      have a := (frame v fun i => n i / ρ.devs i).trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))
      simp only [← mulVec_mulVec, mulVec_diagonal] at a
      exact le_of_eq_of_le (congrArg (· ^ 2) (sum_congr rfl fun i _ => by ring)) (a.trans_eq (congrArg _ (sum_congr rfl fun i _ => by ring)))
    · exact ind_le_one _
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, show (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ by simp, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : exp (-(3 / 8 * 30 ^ 2)) ≤ 2⁻¹ ^ 486 := by
      rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← exp_nat_mul, log_inv]
      exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
    refine (mul_le_mul a (pow_le_pow_right₀ one_le_two hr) (by positivity) (by positivity)).trans_eq ?_
    rw [show 486 = 230 + 256 from rfl, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]

end Glaze.Game.Fixed
