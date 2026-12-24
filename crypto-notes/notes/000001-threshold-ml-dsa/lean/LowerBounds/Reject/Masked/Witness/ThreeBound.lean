import LowerBounds.Reject.Masked.Witness.Three
import LowerBounds.Reject.Masked.Witness.Tails
import LowerBounds.Reject.Masked.Witness.Cut
/-! # One instance of all premises of the bound with a later level -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (discount)
open scoped InnerProductSpace NNReal

namespace Three

/-- Orthonormal directions. -/
def unit (J : Fin 3) : Fin 3 → ℝ := Pi.single J 1

/-- One polynomial of 160 coefficients, the identity as challenge, width 20 and deviation 1. -/
def small : Model 2 1 160 3 Unit where
  data := Measure.dirac ()
  chal _ := 1
  width _ := 20
  spread _ := 1
  key _ := 1
  acc _ _ _ := 0

theorem unit_self (J : Fin 3) : unit J ⬝ᵥ unit J = 1 := by simp [unit]

theorem unit_ne (J J' : Fin 3) (h : J ≠ J') : unit J ⬝ᵥ unit J' = 0 := by simp [unit, h]

theorem inner_unit (J J' : Fin 3) : ⟪(three unit 1).padded J, (three unit 1).padded J'⟫_ℝ = if J = J' then 2 else 0 := by
  rw [gram zero_le_one unit_self unit_ne]; norm_num

theorem small_ok : small.Ok 1 := by
  refine ⟨by unfold small; infer_instance, fun _ _ => measurable_const, measurable_const, fun _ _ _ => zero_le_one,
    fun _ => by norm_num [small], one_pos, fun _ => ⟨?_, fun v => ?_⟩⟩ <;> simp [small, Matrix.one_apply]

theorem proj (h : Fin 2) : ((three unit 1).fresh 0).starProjection (threeShift unit 1 0 h) =
    (1 / 2 : ℝ) • (three unit 1).padded ((three unit 1).first h) := by
  have hb : (three unit 1).span ((0 : Fin 2) : ℕ) = ⊥ := by simp [Chain.span]
  have hf : (three unit 1).fresh 0 = (three unit 1).span 1 := by rw [Chain.fresh, hb]; simp
  rw [hf]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (mem_span (by fin_cases h <;> simp [three]))) fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    have e : (three unit 1).first h = h.castSucc := by fin_cases h <;> rfl
    simp only [e, threeShift, inner_add_left, inner_sub_left, inner_smul_left, inner_unit]
    fin_cases J <;> fin_cases h <;> simp [three] at hJ ⊢ <;> norm_num
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem value_small : value (threeShift unit 1 0) = 5 / 8 := by
  rw [value_eq zero_le_one unit_self unit_ne one_pos (by norm_num)]; norm_num

theorem norm_first (h : Fin 2) : ‖(three unit 1).padded ((three unit 1).first h)‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_unit, if_pos rfl]

theorem norm_comb (c : Fin 2 → ℝ) :
    ‖∑ h, c h • (three unit 1).padded ((three unit 1).first h)‖ ^ 2 = 2 * ∑ h, c h ^ 2 := by
  have e0 : (three unit 1).first 0 = 0 := rfl
  have e1 : (three unit 1).first 1 = 1 := rfl
  simp only [← real_inner_self_eq_norm_sq, Fin.sum_univ_two, e0, e1, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_unit]
  simp; ring

theorem sum_proj : ∑ h, ‖((three unit 1).fresh 0).starProjection (threeShift unit 1 0 h)‖ ^ 2 = 1 := by
  simp only [proj, norm_smul, mul_pow, norm_first]; norm_num

theorem share_small : (three unit 1).share (threeShift unit 1 0) 0 = 4 / 5 := by
  have := value_small
  rw [value, div_eq_iff (by norm_num)] at this
  rw [Chain.share, sum_proj, this]; norm_num

theorem crowd_le : (three unit 1).crowd (threeShift unit 1 0) (1 / (1 - 1 / (2 * 2))) ≤ 36 := by
  have hs : ∀ r : Fin 2, ((∑ J with (three unit 1).level J ≤ r,
      (1 + 1 / (three unit 1).pad J) ^ (1 / (1 - 1 / (2 * 2)) / 2 : ℝ)) ^ (1 / (1 / (1 - 1 / (2 * 2))) : ℝ)) ^ 2 ≤ 36 := fun r => by
    have h2 : ∀ J, (1 + 1 / (three unit 1).pad J) ^ (1 / (1 - 1 / (2 * 2)) / 2 : ℝ) ≤ 2 := fun J => by
      have : (1 + 1 / (three unit 1).pad J) = 2 := by norm_num [three]
      rw [this]
      exact (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans (rpow_one 2).le
    have h0 : ∀ J, 0 ≤ (1 + 1 / (three unit 1).pad J) ^ (1 / (1 - 1 / (2 * 2)) / 2 : ℝ) := fun J =>
      rpow_nonneg (by norm_num [three]) _
    have h6 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J => (three unit 1).level J ≤ r) univ)
      fun J _ _ => h0 J).trans ((sum_le_sum fun J _ => h2 J).trans_eq (by norm_num : _ = (6 : ℝ)))
    have h7 := (rpow_le_rpow (sum_nonneg fun J _ => h0 J) h6 (z := 1 / (1 / (1 - 1 / (2 * 2)))) (by norm_num)).trans
      ((rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (rpow_one 6).le)
    exact (pow_le_pow_left₀ (rpow_nonneg (sum_nonneg fun J _ => h0 J) _) h7 2).trans (by norm_num)
  refine (sum_le_sum_of_subset_of_nonneg (t := {1}) (fun r hr => ?_) fun _ _ _ => sq_nonneg _).trans (by simpa using hs 1)
  have := (mem_filter.1 hr).2.1
  fin_cases r <;> simp_all

theorem inv_tail : 1 / tail 1 ≤ 25 := by
  have h := Tails.le_tail (K := 1) (δ := 1) zero_le_one zero_le_one
  have h1 : √(2 * π) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_le_four]⟩
  have h2 : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_one_lt_d9, exp_pos 1]
  have h3 : 1 / 25 ≤ gaussianPDFReal 0 1 (1 + 1) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 + 1 : ℝ) ^ 2 / 2 = -2 by norm_num, exp_neg, ← mul_inv, one_div]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sqrt_nonneg (2 * π), exp_pos 2]
  have := h3.trans ((one_mul _).symm.trans_le h)
  rw [div_le_iff₀ (Tails.tail_pos zero_le_one)]; linarith

theorem le_rpow {x e : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (he : e ≤ 1) : x ≤ x ^ e :=
  (rpow_one x).symm.trans_le (rpow_le_rpow_of_exponent_ge h0 h1 he)

end Three
open Three

/-- **Witness for the bound with a later level.** At 2 of 3 and error `2^-64`, a model, a chain and numbers meet every
premise of `LowerBound`. The later level has a positive share, the test passes with a positive chance, and the bound lies
under 0.7. -/
theorem witness_bound :
    ∃ (S : Model 2 1 160 3 Unit) (X : Chain 2 3 1 (Fin 3)) (Ξ : Fin 2 → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))
      (τ ε K κ lam ς α α' s s' ℓ : ℝ), ε = 1 / 2 ^ 64 ∧ 0 < S.pass ∧
      S.Ok τ ∧ X.Ok S.key ∧ (∀ J, 0 < X.pad J) ∧ X.Shift Ξ ∧ 0 < ε ∧ KeyFree S X.miss X.lack ε ∧
      0 < K ∧ 0 < κ ∧ 0 < lam ∧ X.Gap lam ∧ X.Peak Ξ ς ∧ ς ≤ 1 ∧ α.HolderConjugate α' ∧ s.HolderConjugate s' ∧
      let b := (2 : ℕ) * √(value Ξ * S.base τ)
      let late := 1 - X.share Ξ 0
      let j := max 1 (κ * α / 2)
      let ϱ := (2 * s' - 1) * late
      let ω := 2 * ℓ ^ 2 - log (1 - 2 * α' * ℓ ^ 2) / (2 * α')
      let x₁ := √(1 / tail K) * √(2 * (2 : ℕ) * ε / lam)
      let x₂ := 2 * √(ε * exp κ) * (1 - (s ^ 2 - s) * ℓ ^ 2) ^ (-(b ^ 2 / (4 * s * ℓ ^ 2))) *
        √(both K ϱ * X.crowd Ξ (1 / (1 - 1 / (2 * s'))))
      (∀ r, b ^ 2 * τ * S.weight τ r / (160 : ℕ) ≤ ℓ ^ 2) ∧ (∀ r, 2 * j * τ * S.weight τ r < (160 : ℕ)) ∧
      2 * α' * ℓ ^ 2 < 1 ∧ (s ^ 2 - s) * ℓ ^ 2 < 1 ∧ ϱ < 1 ∧
      κ ≤ depth K κ * b * (discount (160 : ℕ) (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) *
        discount (160 : ℕ) (j * τ) (S.weight τ) ^ (late / 2)) ∧
      x₁ + x₂ < 1 ∧ 0 < late ∧ exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)) < 0.7 := by
  obtain ⟨acc, h1, h2, h3⟩ := witness_cut 2 1 160 3 Unit (Fin 3) small (three unit 1).miss unit
    ![![1, 0, 1 / 2], ![0, 1, 1 / 2]] 1 (1 / 2 ^ 64) small_ok (fun J => by fin_cases J <;> simp [three])
    ⟨by ext k; fin_cases k <;> norm_num [small],
      fun J h => by fin_cases J <;> fin_cases h <;> simp [three, unit]⟩ (by norm_num)
  refine ⟨{ small with acc := acc }, three unit 1, threeShift unit 1 0, 1, 1 / 2 ^ 64, 1, 1 / 2, 1, 1 / 2, 2, 2, 2, 2, 1 / 12,
    rfl, h3, h1, ok zero_le_one unit_self fun J => by simp [small, unit], fun _ => one_pos,
    shift zero_le_one unit_self unit_ne one_pos (by norm_num), by norm_num, h2, one_pos, by norm_num, one_pos,
    fun c => ?_, fun c => ?_, by norm_num, HolderConjugate.two_two, HolderConjugate.two_two, ?_⟩
  · simp only [norm_comb, norm_first, one_mul, mul_sum, mul_comm, le_refl]
  · simp only [sum_proj]
    simp only [proj, smul_comm (c _), ← smul_sum, norm_smul, mul_pow, norm_comb]
    norm_num; linarith
  have hb : Model.base { small with acc := acc } 1 = 2 / 5 := by simp [Model.base, small]; norm_num
  have hw : Model.weight { small with acc := acc } 1 = fun _ => 1 := by
    funext r; rw [Model.weight, hb]; norm_num [small]
  have e : ((2 : ℕ) : ℝ) * √(5 / 8 * (2 / 5)) = 1 := by
    rw [show (5 / 8 * (2 / 5) : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
  have ej : max (1 : ℝ) (1 / 2 * 2 / 2) = 1 := by norm_num
  simp only [hb, hw, value_small, share_small, e, ej]
  have t1 : √(1 / tail 1) ≤ 5 := sqrt_le_iff.2 ⟨by norm_num, by linarith [inv_tail]⟩
  have t2 : √(2 * ((2 : ℕ) : ℝ) * (1 / 2 ^ 64) / 1) ≤ 1 / 1000 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have t3 : √(1 / 2 ^ 64 * exp (1 / 2)) ≤ 1 / 100000 := sqrt_le_iff.2 ⟨by norm_num, by
    have : exp (1 / 2) ≤ 3 := (exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by linarith [exp_one_lt_d9])
    nlinarith⟩
  have t4 : (1 - (2 ^ 2 - 2) * (1 / 12) ^ 2 : ℝ) ^ (-(1 ^ 2 / (4 * 2 * (1 / 12) ^ 2)) : ℝ) ≤ 2 := by
    rw [show (-(1 ^ 2 / (4 * 2 * (1 / 12) ^ 2)) : ℝ) = -((18 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
    norm_num
  have t5 : √(both 1 ((2 * 2 - 1) * (1 - 4 / 5)) *
      (three unit 1).crowd (threeShift unit 1 0) (1 / (1 - 1 / (2 * 2)))) ≤ 30 := sqrt_le_iff.2 ⟨by norm_num, by
    have := (Tails.both_le zero_le_one ((2 * 2 - 1) * (1 - 4 / 5))).trans inv_tail
    nlinarith [crowd_le, Tails.both_nonneg 1 ((2 * 2 - 1) * (1 - 4 / 5))]⟩
  have u1 := mul_le_mul t1 t2 (sqrt_nonneg _) (by norm_num)
  have u2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left t3 zero_le_two) t4 (by positivity) (by norm_num)) t5
    (sqrt_nonneg _) (by norm_num)
  have d1 := le_rpow (x := 1 - 2 * (1 * 1 * (1 / 2)) * 1 / ((160 : ℕ) : ℝ)) (e := (1 - (1 - 4 / 5)) / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have d2 := le_rpow (x := 1 - 2 * (1 * 1) * 1 / ((160 : ℕ) : ℝ)) (e := (1 - 4 / 5) / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have d3 := Tails.le_depth (K := 1) (κ := 1 / 2) one_pos (by norm_num)
  have l1 := one_sub_inv_le_log_of_pos (x := 1 - 2 * 2 * (1 / 12) ^ 2) (by norm_num)
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, by norm_num, by norm_num, by norm_num, ?_, by linarith, by norm_num, ?_⟩
  · simp only [discount, Fin.prod_univ_one, rpow_one]
    refine le_trans (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_right d3 zero_le_one)
      (mul_le_mul d1 d2 (by norm_num) (by positivity)) (by norm_num) (by linarith))
  · generalize √(1 / tail 1) * _ = x at u1 ⊢
    generalize 2 * √_ * _ * _ = y at u2 ⊢
    generalize log _ = z at l1 ⊢
    have hz : exp (-(1 / 2) + (2 * (1 / 12) ^ 2 - z / (2 * 2))) ≤ 1 / 1.47 := by
      rw [le_div_iff₀ (by norm_num)]
      have := add_one_le_exp (-(-(1 / 2) + (2 * (1 / 12) ^ 2 - z / (2 * 2))))
      rw [exp_neg] at this
      have hp := exp_pos (-(1 / 2) + (2 * (1 / 12) ^ 2 - z / (2 * 2)))
      rw [← one_div, le_div_iff₀ hp] at this
      norm_num at l1
      nlinarith
    have : (0.99 : ℝ) * 0.99 ≤ (1 - x) * (1 - x - y) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    rw [div_lt_iff₀ (by linarith)]
    linarith

end LowerBounds.Reject.Masked.Witness
