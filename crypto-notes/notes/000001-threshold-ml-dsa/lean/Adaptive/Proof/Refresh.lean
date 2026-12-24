import Adaptive.Statement.Refresh
import Common.Tools.Mean
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
/-! Both bounds follow a potential along the epochs: a sum of squares, and an exponential. -/
noncomputable section
namespace Adaptive.Refresh
open Classical Finset Common
open scoped ENNReal
variable {St K ι : Type} [Fintype K] [Nonempty K]

theorem card_pos' : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos

theorem mean_unif_ofReal (f : K → ℝ) (h : ∀ b, 0 ≤ f b) :
    mean (unif K) (fun b => ENNReal.ofReal (f b)) = ENNReal.ofReal ((∑ b, f b) / Fintype.card K) := by
  rw [mean, tsum_fintype, ENNReal.ofReal_div_of_pos card_pos', ENNReal.ofReal_sum_of_nonneg fun b _ => h b,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_sum]
  simp

theorem event_eq (p : PMF (ι → ℝ)) (A : (ι → ℝ) → Prop) : p.toOuterMeasure {r | A r} = mean p fun r => ind (A r) := by
  rw [PMF.toOuterMeasure_apply, mean]
  congr 1; funext r
  by_cases h : A r <;> simp [Set.indicator, ind, h]

theorem far_of_miss {κ y : ℝ} {E : ℕ} {n : ℤ} (hκ : 0 < κ) (hE : 0 < E) (h : round (y / (κ * E)) ≠ n) :
    κ * E / 2 ≤ |y - E * (κ * n)| := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hp : 0 < κ * E := mul_pos hκ hE'
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  apply h
  rw [round_eq, Int.floor_eq_iff]
  constructor
  · have : (n : ℝ) - 1 / 2 ≤ y / (κ * E) := by rw [le_div_iff₀ hp]; nlinarith [hlt.1]
    linarith
  · have : y / (κ * E) < (n : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hp]; nlinarith [hlt.2]
    linarith

omit [Nonempty K] in
theorem centred {P : Scheme St K ι} {κ : ℝ} {s : ι → ℤ} (hb : P.Balanced κ s) (σ : St) (x : ι) :
    ∑ k, (P.view σ k x - κ * s x) = 0 := by
  rw [sum_sub_distrib, hb σ x]; simp

theorem squares (P : Scheme St K ι) {κ m : ℝ} {s : ι → ℤ} (X : Finset ι) (hm : 0 ≤ m) (hb : P.Balanced κ s)
    (hv : ∀ σ, mean (P.deal σ) (fun σ' => ENNReal.ofReal (P.spread κ s X σ')) ≤ ENNReal.ofReal m) (E : ℕ) :
    ∀ (σ : St) (c : ι → ℝ), mean (P.total E σ) (fun r => ENNReal.ofReal (∑ x ∈ X, (c x + r x - E * (κ * s x)) ^ 2))
      ≤ ENNReal.ofReal (∑ x ∈ X, c x ^ 2 + E * m) := by
  induction E with
  | zero => intro σ c; simp [Scheme.total]
  | succ E ih =>
    intro σ c
    have hc : 0 ≤ ∑ x ∈ X, c x ^ 2 + E * m := by positivity
    simp only [Scheme.total, mean_bind, mean_map]
    calc _ ≤ mean (P.deal σ) (fun σ' => ENNReal.ofReal (∑ x ∈ X, c x ^ 2 + E * m) + ENNReal.ofReal (P.spread κ s X σ')) := by
          refine mean_mono _ fun σ' _ => ?_
          calc _ ≤ mean (unif K) (fun k => ENNReal.ofReal (∑ x ∈ X, (c x + (P.view σ' k x - κ * s x)) ^ 2 + E * m)) := by
                refine mean_mono _ fun k _ => ?_
                refine le_of_eq_of_le ?_ (ih (P.note σ' k) fun x => c x + (P.view σ' k x - κ * s x))
                congr 1; funext r; congr 1
                refine sum_congr rfl fun x _ => ?_
                simp only [Pi.add_apply]; push_cast; ring
            _ = _ := by
                have hs : 0 ≤ P.spread κ s X σ' := sum_nonneg fun x _ => by have := card_pos' (K := K); positivity
                rw [mean_unif_ofReal _ fun k => by positivity, ← ENNReal.ofReal_add hc hs]
                congr 1
                have hK := (card_pos' (K := K)).ne'
                have h1 : ∀ x, ∑ k, (c x + (P.view σ' k x - κ * s x)) ^ 2
                    = Fintype.card K * c x ^ 2 + ∑ k, (P.view σ' k x - κ * s x) ^ 2 := by
                  intro x
                  have : ∀ k, (c x + (P.view σ' k x - κ * s x)) ^ 2
                      = c x ^ 2 + 2 * c x * (P.view σ' k x - κ * s x) + (P.view σ' k x - κ * s x) ^ 2 := fun k => by ring
                  simp only [this, sum_add_distrib, ← mul_sum, centred hb σ' x]; simp
                rw [sum_add_distrib, sum_comm]
                simp only [h1, Scheme.spread, sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
                field_simp; ring
      _ ≤ ENNReal.ofReal (∑ x ∈ X, c x ^ 2 + E * m) + ENNReal.ofReal m := by
          rw [mean_add, mean_const]; exact add_le_add le_rfl (hv σ)
      _ = _ := by rw [← ENNReal.ofReal_add hc hm]; congr 1; push_cast; ring

theorem meanSquare : MeanSquare := by
  intro St K ι _ _ P κ v s X E σ hκ hv hE hb h
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hd : 0 < (κ * E / 2) ^ 2 := by positivity
  have hs := squares P X (by positivity) hb h E σ 0
  rw [Scheme.miss, event_eq]
  calc _ ≤ mean (P.total E σ) (fun r => ENNReal.ofReal (((κ * E / 2) ^ 2)⁻¹) *
          ENNReal.ofReal (∑ x ∈ X, ((0 : ι → ℝ) x + r x - E * (κ * s x)) ^ 2)) := by
        refine mean_mono _ fun r _ => ?_
        by_cases hr : ∃ x ∈ X, round (r x / (κ * E)) ≠ s x
        · obtain ⟨x, hx, hne⟩ := hr
          refine (ind_le_one _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_inv_mul, le_div_iff₀ hd, one_mul]
          refine le_trans ?_ (single_le_sum (f := fun x => ((0 : ι → ℝ) x + r x - E * (κ * s x)) ^ 2)
            (fun _ _ => sq_nonneg _) hx)
          have := far_of_miss hκ hE hne
          simp only [Pi.zero_apply, zero_add]
          rw [← sq_abs (r x - _)]
          exact pow_le_pow_left₀ (by positivity) this 2
        · simp [ind_neg hr]
    _ ≤ _ := by
        rw [mean_mul]
        refine (mul_le_mul_right hs _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [Pi.zero_apply]; simp; field_simp; ring

/-- Hoeffding's lemma for a uniform draw. -/
theorem hoeffding (f : K → ℝ) {a W : ℝ} (hW : 0 ≤ W) (h0 : ∑ k, f k = 0) (hf : ∀ k, f k ∈ Set.Icc a (a + W)) (t : ℝ) :
    (∑ k, Real.exp (t * f k)) / Fintype.card K ≤ Real.exp (t ^ 2 * W ^ 2 / 8) := by
  let _ : MeasurableSpace K := ⊤
  have : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  have hI : ∀ g : K → ℝ, ∫ k, g k ∂(PMF.uniformOfFintype K).toMeasure = (∑ k, g k) / Fintype.card K := by
    intro g
    rw [PMF.integral_eq_sum]
    simp [← mul_sum, div_eq_inv_mul]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := (PMF.uniformOfFintype K).toMeasure) (X := f) (a := a) (b := a + W)
    (measurable_from_top.aemeasurable) (Filter.Eventually.of_forall hf) (by rw [hI, h0, zero_div])).mgf_le t
  rw [ProbabilityTheory.mgf, hI] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  simp [abs_of_nonneg hW]; ring

theorem exponentials (P : Scheme St K ι) {κ W : ℝ} {s : ι → ℤ} (x : ι) (hW : 0 ≤ W) (hb : P.Balanced κ s)
    (hr : ∀ σ, ∃ a, ∀ k, P.view σ k x ∈ Set.Icc a (a + W)) (t : ℝ) (E : ℕ) :
    ∀ (σ : St) (c : ℝ), mean (P.total E σ) (fun r => ENNReal.ofReal (Real.exp (c + t * (r x - E * (κ * s x)))))
      ≤ ENNReal.ofReal (Real.exp (c + E * (t ^ 2 * W ^ 2 / 8))) := by
  induction E with
  | zero => intro σ c; simp [Scheme.total]
  | succ E ih =>
    intro σ c
    simp only [Scheme.total, mean_bind, mean_map]
    refine mean_le _ fun σ' _ => ?_
    calc _ ≤ mean (unif K) (fun k => ENNReal.ofReal
            (Real.exp (c + E * (t ^ 2 * W ^ 2 / 8)) * Real.exp (t * (P.view σ' k x - κ * s x)))) := by
          refine mean_mono _ fun k _ => ?_
          refine le_of_eq_of_le ?_ ((ih (P.note σ' k) (c + t * (P.view σ' k x - κ * s x))).trans (le_of_eq ?_))
          · congr 1; funext r; congr 2
            simp only [Pi.add_apply]; push_cast; ring
          · rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          rw [mean_unif_ofReal _ fun k => by positivity, ← mul_sum, mul_div_assoc]
          refine ENNReal.ofReal_le_ofReal ?_
          obtain ⟨a, ha⟩ := hr σ'
          have := hoeffding (fun k => P.view σ' k x - κ * s x) (a := a - κ * s x) hW (centred hb σ' x)
            (fun k => ⟨by linarith [(ha k).1], by linarith [(ha k).2]⟩) t
          refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (le_of_eq ?_)
          rw [← Real.exp_add]; congr 1; push_cast; ring

theorem range : Range := by
  intro St K ι _ _ P κ W s X E σ hκ hW hE hb h
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  rw [Scheme.miss, event_eq]
  refine (mean_ind_exists_le X _ fun x (r : ι → ℝ) => round (r x / (κ * E)) ≠ s x).trans ?_
  have one : ∀ x ∈ X, mean (P.total E σ) (fun r => ind (round (r x / (κ * E)) ≠ s x))
      ≤ ENNReal.ofReal (2 * Real.exp (-(κ ^ 2 * E) / (2 * W ^ 2))) := by
    intro x hx
    set t : ℝ := 2 * κ / W ^ 2 with ht
    have ht0 : 0 < t := by positivity
    have side := fun u => exponentials P x hW.le hb (fun σ => h σ x hx) u E σ (-(t * (κ * E / 2)))
    have e : -(t * (κ * E / 2)) + E * (t ^ 2 * W ^ 2 / 8) = -(κ ^ 2 * E) / (2 * W ^ 2) := by
      rw [ht]; field_simp; ring
    calc _ ≤ mean (P.total E σ) (fun r =>
            ENNReal.ofReal (Real.exp (-(t * (κ * E / 2)) + t * (r x - E * (κ * s x)))) +
            ENNReal.ofReal (Real.exp (-(t * (κ * E / 2)) + -t * (r x - E * (κ * s x))))) := by
          refine mean_mono _ fun r _ => ?_
          by_cases hr : round (r x / (κ * E)) ≠ s x
          · refine (ind_le_one _).trans ?_
            have hf := far_of_miss hκ hE hr
            rcases le_abs.1 hf with h1 | h1
            · refine le_add_right ?_
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
            · refine le_add_left ?_
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
          · simp [ind_neg hr]
      _ ≤ _ := by
          rw [mean_add, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          refine add_le_add ((side t).trans (le_of_eq ?_)) ((side (-t)).trans (le_of_eq ?_))
          · rw [e]
          · rw [neg_sq, e]
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem exp_count : (5120 : ℝ) ≤ Real.exp (2187 / 256) := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (2980 : ℝ) ≤ Real.exp 8 := by
    have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 8)
  have h3 : (1.72 : ℝ) ≤ Real.exp (139 / 256) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    simp [sum_range_succ, Nat.factorial]; norm_num
  have : Real.exp (2187 / 256) = Real.exp 8 * Real.exp (139 / 256) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem tenPieces : TenPieces := by
  intro St deal piece note s σ hs hb
  have hv : ∀ σ k x, (pieces deal piece note).view σ k x = s x - piece σ k x := by
    intro σ k x
    simp only [pieces]
    rw [← hs σ x, ← add_sum_erase _ _ (mem_univ k)]; push_cast; ring
  refine (range St (Fin 10) (Fin 1280) _ (9 / 10) 8 s univ 1350 σ (by norm_num) (by norm_num) (by norm_num) ?_ ?_).trans ?_
  · intro σ x
    simp only [hv, sum_sub_distrib]
    have : ∑ k, (piece σ k x : ℝ) = s x := by exact_mod_cast hs σ x
    rw [this]; simp; ring
  · intro σ x _
    refine ⟨s x - 4, fun k => ?_⟩
    have := abs_le.1 (hb σ k x)
    have h1 : (-4 : ℝ) ≤ piece σ k x := by exact_mod_cast this.1
    have h2 : (piece σ k x : ℝ) ≤ 4 := by exact_mod_cast this.2
    rw [hv]; constructor <;> linarith
  · have e : -(((9 : ℝ) / 10) ^ 2 * (1350 : ℕ)) / (2 * 8 ^ 2) = -(2187 / 256) := by norm_num
    rw [e, Real.exp_neg, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have := exp_count
    have hp := Real.exp_pos (2187 / 256 : ℝ)
    simp only [card_univ, Fintype.card_fin]
    rw [← div_eq_mul_inv, div_le_iff₀ hp]; push_cast; linarith

end Adaptive.Refresh
