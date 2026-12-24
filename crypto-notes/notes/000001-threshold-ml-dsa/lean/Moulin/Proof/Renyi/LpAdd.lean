import Moulin.Proof.Renyi.HermOrthGen
import Moulin.Proof.Renyi.LpBase

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma map_unit {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    MeasurePreserving (fun x : ι → ℝ => ∑ i, u i * x i) (γ ι) γ1 := by
  refine ⟨by fun_prop, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_apply_real, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), charFun_gaussianReal]
  have e : ∀ x : ι → ℝ, Complex.exp (t * ((∑ i, u i * x i : ℝ) : ℂ) * Complex.I)
      = ∏ i, Complex.exp (((t * u i : ℝ) : ℂ) * (x i : ℝ) * Complex.I) := fun x => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_; ring
  simp_rw [e]
  unfold γ
  rw [integral_fintype_prod_eq_prod
    (f := fun i (x : ℝ) => Complex.exp (((t * u i : ℝ) : ℂ) * (x : ℝ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  have hu' : ∑ i, (u i : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  calc _ = -((t : ℂ) ^ 2 / 2) * ∑ i, (u i : ℂ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; ring
    _ = _ := by rw [hu']; push_cast; ring

lemma integrable_wick (x : ℝ) (k : ℕ) :
    Integrable (fun g : ℝ => ((x : ℂ) + Complex.I * (g : ℝ)) ^ k) γ1 := by
  have hid : AllMom γ1 fun y : ℝ => |y| := fun p hp => (memLp_id_gaussianReal' p hp).abs
  refine (((AllMom.const |x|).add hid).pow k).integrable.mono' (by fun_prop) (ae_of_all _ fun g => ?_)
  rw [norm_pow]
  gcongr
  refine (norm_add_le _ _).trans ?_
  simp

lemma He_add {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) (k : ℕ) (x : ι → ℝ) :
    He k (∑ i, u i * x i) = ∑ m ∈ piAntidiag (univ : Finset ι) k,
      (Nat.multinomial univ m : ℝ) * ∏ i, (u i ^ m i * He (m i) (x i)) := by
  have key : ((He k (∑ i, u i * x i) : ℝ) : ℂ) = ∑ m ∈ piAntidiag (univ : Finset ι) k,
      (Nat.multinomial univ m : ℂ) * ∏ i, ((u i : ℂ) ^ m i * (He (m i) (x i) : ℝ)) := by
    rw [herm_wick, ← (map_unit hu).map_eq, integral_map (map_unit hu).measurable.aemeasurable (by fun_prop)]
    have e : ∀ g : ι → ℝ, (((∑ i, u i * x i : ℝ) : ℂ) + Complex.I * ((∑ i, u i * g i : ℝ) : ℂ)) ^ k
        = ∑ m ∈ piAntidiag (univ : Finset ι) k, (Nat.multinomial univ m : ℂ) *
          ∏ i, ((u i : ℂ) ^ m i * ((x i : ℂ) + Complex.I * (g i : ℝ)) ^ m i) := fun g => by
      simp_rw [← mul_pow]
      rw [← sum_pow_eq_sum_piAntidiag]
      congr 1; push_cast; rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_; ring
    simp_rw [e]
    unfold γ
    rw [integral_finsetSum _ fun m _ => (Integrable.fintype_prod
      (f := fun i (g : ℝ) => (u i : ℂ) ^ m i * ((x i : ℂ) + Complex.I * (g : ℝ)) ^ m i)
      fun i => (integrable_wick _ _).const_mul _).const_mul _]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun i (g : ℝ) => (u i : ℂ) ^ m i * ((x i : ℂ) + Complex.I * (g : ℝ)) ^ m i)]
    simp_rw [integral_const_mul, herm_wick _ _]
  exact_mod_cast key

lemma multinomial_eq {k : ℕ} {m : ι → ℕ} (hm : m ∈ piAntidiag (univ : Finset ι) k) :
    (Nat.multinomial univ m : ℝ) = k ! / ∏ i, ((m i)! : ℝ) := by
  have h1 := Nat.multinomial_spec univ m
  rw [(mem_piAntidiag.1 hm).1] at h1
  have : (∏ i, ((m i)! : ℝ)) * Nat.multinomial univ m = k ! := by exact_mod_cast h1
  rw [← this]
  have : (0 : ℝ) < ∏ i, ((m i)! : ℝ) := by positivity
  field_simp

theorem addFormula : AddFormulaSpec := by
  intro ι _ _ u hu k x
  rw [h, He_add hu, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hP : (0 : ℝ) < ∏ i, ((m i)! : ℝ) := by positivity
  have hk : (0 : ℝ) < k ! := by positivity
  rw [multinomial_eq hm, Hm]
  simp_rw [h]
  rw [prod_mul_distrib, prod_div_distrib, ← Real.sqrt_prod _ fun i _ => by positivity,
    Real.sqrt_div hk.le]
  have a1 := Real.mul_self_sqrt hP.le
  have a2 := Real.mul_self_sqrt hk.le
  have b1 := Real.sqrt_pos.2 hP
  have b2 := Real.sqrt_pos.2 hk
  set s := √(∏ i, ((m i)! : ℝ))
  set t := √(k ! : ℝ)
  rw [← a1, ← a2]
  field_simp

end Moulin.Proof.Renyi
