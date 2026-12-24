import MomentMatching.Proof.Hermite
import MomentMatching.Proof.Poisson
import MomentMatching.Witness.Toy
/-! # The premises on the toy -/

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Witness.Proof

theorem int_exp (t : ℝ) : ∫ ξ, Real.exp (t * ξ) ∂γ1 = Real.exp (t ^ 2 / 2) := by
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at this
  exact this

theorem integrable_exp (t : ℝ) : Integrable (fun ξ => Real.exp (t * ξ)) γ1 :=
  integrable_exp_mul_gaussianReal t

theorem pr_one : pr ruleOne.ψ = 1 := by simp [pr, ruleOne]

theorem Rf_one (B u : ℝ) : Rf B (pr ruleOne.ψ) ruleOne.ψ u = Real.exp (B * u - B ^ 2 / 2) := by
  rw [pr_one]; simp [Rf, ruleOne]

theorem int_shift_exp (B x τ : ℝ) :
    ∫ ξ, (Real.exp (B * (x + τ * ξ) - B ^ 2 / 2) - 1) ∂γ1 = Real.exp (B * x - B ^ 2 / 2 + B ^ 2 * τ ^ 2 / 2) - 1 := by
  have e : ∀ ξ, Real.exp (B * (x + τ * ξ) - B ^ 2 / 2) = Real.exp (B * x - B ^ 2 / 2) * Real.exp ((B * τ) * ξ) :=
    fun ξ => by rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_sub ((integrable_exp _).const_mul _) (integrable_const 1), integral_const_mul, int_exp,
    integral_const]
  have hu : γ1.real Set.univ = 1 := by simp
  rw [hu, one_smul, ← Real.exp_add]; ring_nf

theorem Tr_delta (B ρ x : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Tr ρ (δf B ruleOne) x = Real.exp (B * ρ * x - (B * ρ) ^ 2 / 2) - 1 := by
  unfold Tr δf
  simp only [Rf_one]
  have := int_shift_exp B (ρ * x) (√(1 - ρ ^ 2))
  rw [show (fun ξ => Real.exp (B * (ρ * x + √(1 - ρ ^ 2) * ξ) - B ^ 2 / 2) - 1) =
    fun ξ => Real.exp (B * (ρ * x + √(1 - ρ ^ 2) * ξ) - B ^ 2 / 2) - 1 from rfl] at this
  rw [this, Real.sq_sqrt (by nlinarith)]
  congr 2; ring

theorem n2_Tr_delta (B ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    n2 (Tr ρ (δf B ruleOne)) = ENNReal.ofReal (Real.exp (B ^ 2 * ρ ^ 2) - 1) ^ (1 / 2 : ℝ) := by
  unfold n2
  congr 1
  simp_rw [Tr_delta B ρ _ h0 h1]
  set a := B * ρ
  have e : ∀ x, (Real.exp (a * x - a ^ 2 / 2) - 1) ^ 2 =
      Real.exp (-a ^ 2) * Real.exp ((2 * a) * x) - 2 * (Real.exp (-a ^ 2 / 2) * Real.exp (a * x)) + 1 := by
    intro x
    have h : ∀ y, (Real.exp y - 1) ^ 2 = Real.exp (2 * y) - 2 * Real.exp y + 1 := by
      intro y; rw [show 2 * y = y + y by ring, Real.exp_add]; ring
    rw [h, show 2 * (a * x - a ^ 2 / 2) = -a ^ 2 + 2 * a * x by ring, Real.exp_add,
      show a * x - a ^ 2 / 2 = -a ^ 2 / 2 + a * x by ring, Real.exp_add]
  have hint : Integrable (fun x => (Real.exp (a * x - a ^ 2 / 2) - 1) ^ 2) γ1 := by
    simp_rw [e]
    exact (((integrable_exp _).const_mul _).sub (((integrable_exp _).const_mul _).const_mul 2)).add
      (integrable_const 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  simp_rw [e]
  have i1 : Integrable (fun x => Real.exp (-a ^ 2) * Real.exp ((2 * a) * x)) γ1 := (integrable_exp _).const_mul _
  have i2 : Integrable (fun x => 2 * (Real.exp (-a ^ 2 / 2) * Real.exp (a * x))) γ1 :=
    ((integrable_exp _).const_mul _).const_mul 2
  rw [integral_add (f := fun x => Real.exp (-a ^ 2) * Real.exp ((2 * a) * x) -
      2 * (Real.exp (-a ^ 2 / 2) * Real.exp (a * x))) (i1.sub i2) (integrable_const 1),
    integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, int_exp, int_exp,
    integral_const]
  have hu : γ1.real Set.univ = 1 := by simp
  rw [hu, one_smul, ← Real.exp_add, ← Real.exp_add]
  have h1 : -a ^ 2 + (2 * a) ^ 2 / 2 = a ^ 2 := by ring
  have h2 : -a ^ 2 / 2 + a ^ 2 / 2 = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  simp only [a]; ring_nf

theorem Ab0_surj : Function.Surjective Ab0 := fun _ => ⟨0, rfl⟩

theorem good_toy : Proof.Theta.Good Ab0 (fun _ : Unit => (3 / 4 : ℝ) / √2 * 4) (1 / 100) := by
  unfold Proof.Theta.Good
  have hs : (2 : ℝ) ≤ (3 / 4 : ℝ) / √2 * 4 := by
    have h2 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hp : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
  have h1 := Proof.Gauss.eps_le_delta Ab0 (n := 1) one_pos rfl (s := (3 / 4 : ℝ) / √2 * 4) (by linarith)
  simp only [Nat.cast_one, div_one] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (Proof.Gauss.delta_antitone (by norm_num) hs).trans (Proof.Gauss.delta_two_le.trans ?_)
  have : (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ (2 : ℝ) ^ (-(7 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine this.trans ?_
  rw [Real.rpow_neg (by norm_num)]; norm_num

theorem D0_toy (B : ℝ) : D0 B ruleOne envOne = 0 := by
  simp [D0, envOne]

theorem dr_toy (h : ℕ) (B : ℝ) (r : ℕ) : dr h B ruleOne envOne r = 0 := by
  unfold dr n2 Tr
  simp [envOne]

theorem LD_toy (h : ℕ) (B : ℝ) : LD h B ruleOne envOne = 0 := by
  unfold LD
  simp [dr_toy]

theorem Nr_toy (h r : ℕ) (hr : r ≤ h) (hh : 0 < h) : Nr h (1 / 100) ruleOne r ≤ ENNReal.ofReal (1 / 50) := by
  unfold Nr
  have hρ0 : 0 ≤ ρr h r := Real.sqrt_nonneg _
  have hρ1 : ρr h r ≤ 1 := by
    unfold ρr; rw [Real.sqrt_le_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)
  rw [n2_Tr_delta _ _ hρ0 hρ1]
  have hx : |(1 / 100 : ℝ) ^ 2 * ρr h r ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : ρr h r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have he := Real.abs_exp_sub_one_le hx
  have hb : Real.exp ((1 / 100 : ℝ) ^ 2 * ρr h r ^ 2) - 1 ≤ (1 / 50) ^ 2 := by
    have : |(1 / 100 : ℝ) ^ 2 * ρr h r ^ 2| ≤ (1 / 100) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have : ρr h r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have := (le_abs_self _).trans he
    nlinarith
  calc ENNReal.ofReal (Real.exp ((1 / 100 : ℝ) ^ 2 * ρr h r ^ 2) - 1) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((1 / 50) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (1 / 50) := by
        rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem Lsum_toy : Lsum 2 (1 / 100) ruleOne + LD 2 (1 / 100) ruleOne envOne / 2 ≤ 1 := by
  rw [LD_toy, ENNReal.zero_div, add_zero]
  unfold Lsum
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_pair (by norm_num)]
  have h1 := Nr_toy 2 1 (by norm_num) (by norm_num)
  have h2 := Nr_toy 2 2 le_rfl (by norm_num)
  have hc1 : ((Nat.choose 2 1 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  have hc2 : ((Nat.choose 2 2 : ℕ) : ℝ≥0∞) = 1 := by norm_num
  rw [hc1, hc2, pow_one, one_mul]
  calc 2 * Nr 2 (1 / 100) ruleOne 1 + Nr 2 (1 / 100) ruleOne 2 ^ 2
      ≤ 2 * ENNReal.ofReal (1 / 50) + ENNReal.ofReal (1 / 50) ^ 2 := by gcongr
    _ ≤ 1 := by
        rw [← ENNReal.ofReal_pow (by norm_num), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_one.2 (by norm_num)

theorem dp_toy (u : ℝ) : δp (1 / 100) ruleOne envOne u = Real.exp (1 / 100 * u - (1 / 100) ^ 2 / 2) - 1 := by
  simp [δp, Rf, pr_one, envOne]

theorem dm_toy (u : ℝ) : δm (1 / 100) ruleOne envOne u = Real.exp (1 / 100 * u - (1 / 100) ^ 2 / 2) - 1 := by
  simp [δm, Rf, pr_one, envOne]

theorem smooth_bound (x τ : ℝ) (hτ : τ ^ 2 ≤ 1) :
    ENNReal.ofReal |∫ ξ, (Real.exp (1 / 100 * (x + τ * ξ) - (1 / 100) ^ 2 / 2) - 1) ∂γ1| ≤
      ENNReal.ofReal (Real.exp (1 / 100 * |x|)) := by
  rw [int_shift_exp]
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  · have : 1 / 100 * x - (1 / 100) ^ 2 / 2 + (1 / 100) ^ 2 * τ ^ 2 / 2 ≤ 1 / 100 * |x| := by
      have := le_abs_self x; nlinarith
    have := Real.exp_le_exp.2 this
    linarith [Real.exp_pos (1 / 100 * x - (1 / 100) ^ 2 / 2 + (1 / 100) ^ 2 * τ ^ 2 / 2)]
  · have h1 : 1 ≤ Real.exp (1 / 100 * |x|) := Real.one_le_exp (by positivity)
    linarith [Real.exp_pos (1 / 100 * x - (1 / 100) ^ 2 / 2 + (1 / 100) ^ 2 * τ ^ 2 / 2)]

theorem xiOK_toy : XiOK 2 (1 / 100) ruleOne envOne XT := by
  refine ⟨fun r => ?_, ?_, fun r hr x => ⟨?_, ?_⟩, fun x => ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  · intro a _ b _ hab
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  · have hr' := Finset.mem_Icc.1 hr
    have hτ : √(1 - (r : ℝ) / 2) ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by norm_num)]; exact_mod_cast hr'.2)]
      have : (0 : ℝ) ≤ r / 2 := by positivity
      linarith
    simp only [dp_toy, XT]
    have := smooth_bound x (√(1 - (r : ℝ) / 2)) hτ
    convert this using 4
  · have hr' := Finset.mem_Icc.1 hr
    have hτ : √(1 - (r : ℝ) / 2) ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by norm_num)]; exact_mod_cast hr'.2)]
      have : (0 : ℝ) ≤ r / 2 := by positivity
      linarith
    simp only [dm_toy, XT]
    have := smooth_bound x (√(1 - (r : ℝ) / 2)) hτ
    convert this using 4
  · simp only [XT, Rf, pr_one, envOne, one_mul, div_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := le_abs_self x; nlinarith
  · simp [XT]
  · intro a b hab
    first | (simp only [XT]; done) | (simp only [XT]; exact_mod_cast Nat.add_lt_add_right hab 1) |
      (show (a : ℝ) + 1 < (b : ℝ) + 1; exact_mod_cast Nat.add_lt_add_right hab 1)
  · exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

end MomentMatching.Witness.Proof
end

section
open scoped ENNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Witness.Proof

theorem near_toy (i : Fin 2) : NearS σT (cR (0 : Matrix Unit Unit ℤ) (xT i)) (1 / 100) 0 (θT i) := by
  refine ⟨fun r => ?_, fun r ξ => by simp [θT]⟩
  unfold θT score
  fun_prop

end MomentMatching.Witness.Proof
end

section
open scoped BigOperators
open Finset
namespace MomentMatching.Witness.Proof

theorem infDist_basis (i : Fin 2) :
    Metric.infDist (∑ j, eb j) (Submodule.span ℝ (eb '' (({i} : Finset (Fin 2)) : Set (Fin 2))) : Set _) = 1 := by
  set j : Fin 2 := if i = 0 then 1 else 0
  have hij : j ≠ i := by fin_cases i <;> simp [j]
  have hs : ∑ k, eb k = eb i + eb j := by
    fin_cases i <;> simp [j, Fin.sum_univ_two, add_comm]
  have hspan : (Submodule.span ℝ (eb '' (({i} : Finset (Fin 2)) : Set (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      (Submodule.span ℝ {eb i} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [Set.image_singleton]
  rw [hspan]
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := ∑ k, eb k)
      (Submodule.subset_span (R := ℝ) (Set.mem_singleton (eb i)))
    refine this.trans (le_of_eq ?_)
    rw [hs, dist_eq_norm, add_sub_cancel_left]
    simp [eb]
  · refine (Metric.le_infDist (by exact ⟨0, Submodule.zero_mem _⟩)).2 fun w hw => ?_
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [hs, dist_eq_norm]
    have hc : (eb i + eb j - t • eb i) j = 1 := by simp [eb, hij]
    set v := eb i + eb j - t • eb i
    have h2 : |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have := Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using this
    rw [hc, abs_one, one_pow] at h2
    nlinarith [norm_nonneg v]

theorem powersetCard_two : powersetCard 1 (univ : Finset (Fin 2)) = {{0}, {1}} := by decide

theorem len_tight :
    let s := ∑ i, eb i
    let r : Finset (Fin 2) → ℝ := fun C => Metric.infDist s (Submodule.span ℝ (eb '' (C : Set (Fin 2))))
    let rbar := (∑ C ∈ powersetCard 1 univ, r C) / ((2 : ℕ).choose 1 : ℝ)
    rbar = 1 ∧ rbar ^ 2 / (2 : ℕ) * (1 + √((((2 : ℕ) : ℝ) - 1) * (1 : ℕ) / (((2 : ℕ) : ℝ) - (1 : ℕ)))) ^ 2 = 2 ∧
      ∑ i, ‖eb i‖ ^ 2 = 2 := by
  intro s r rbar
  have hr : rbar = 1 := by
    simp only [rbar, r, s, powersetCard_two]
    rw [Finset.sum_pair (by decide)]
    rw [infDist_basis 0, infDist_basis 1]; norm_num
  refine ⟨hr, ?_, ?_⟩
  · rw [hr]; norm_num
  · simp [eb]

end MomentMatching.Witness.Proof
end
