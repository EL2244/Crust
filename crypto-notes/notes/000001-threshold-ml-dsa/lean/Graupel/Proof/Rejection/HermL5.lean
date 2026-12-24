import Graupel.Proof.Rejection.HermL5Closed
import Graupel.Proof.Rejection.HermL5Cosh
open Graupel.Rejection.Abstract

open Finset Matrix Polynomial
open scoped Nat

namespace Mldsa.LawG

lemma iteratedDeriv_gen {β : Type} [Fintype β] (Z : β → ℂ) (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => ∑ e, Complex.exp (s * Z e - s ^ 2 / 2)) =
      fun s => ∑ e, aeval (Z e - s) (hermite k) * Complex.exp (s * Z e - s ^ 2 / 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun e _ => ?_)
    have h1 : HasDerivAt (fun s : ℂ => aeval (Z e - s) (hermite n))
        (aeval (Z e - s) (derivative (hermite n)) * (-1)) s :=
      (Polynomial.hasDerivAt_aeval (hermite n) (Z e - s)).comp s ((hasDerivAt_id s).const_sub (Z e))
    have h2 : HasDerivAt (fun s : ℂ => Complex.exp (s * Z e - s ^ 2 / 2))
        (Complex.exp (s * Z e - s ^ 2 / 2) * (Z e - s)) s := by
      have := (((hasDerivAt_id s).mul_const (Z e)).sub ((hasDerivAt_pow 2 s).div_const 2)).cexp
      refine this.congr_deriv ?_
      simp
    refine (h1.mul h2).congr_deriv ?_
    rw [hermite_succ]; simp; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_exp_sign (u : ι → ℝ) (s : ℂ) :
    ∑ ε : ι → Bool, Complex.exp (s * ((∑ a, sign ε a * u a : ℝ) : ℂ)) =
      2 ^ Fintype.card ι * ∏ a, Complex.cosh (s * u a) := by
  have h1 : ∀ ε : ι → Bool, Complex.exp (s * ((∑ a, sign ε a * u a : ℝ) : ℂ)) =
      ∏ a, Complex.exp (if ε a then s * u a else -(s * u a)) := by
    intro ε
    rw [← Complex.exp_sum]; congr 1
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold sign; split_ifs <;> simp
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool))
    (fun a (b : Bool) => Complex.exp (if b then s * u a else -(s * u a)))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← Complex.two_cosh]
  rw [prod_mul_distrib]; simp

lemma norm_gen_le (u : ι → ℝ) (s : ℂ) :
    ‖∑ ε : ι → Bool, Complex.exp (s * ((∑ a, sign ε a * u a : ℝ) : ℂ) - s ^ 2 / 2)‖ ≤
      2 ^ Fintype.card ι *
        Real.exp (‖s‖ ^ 2 * |∑ a, u a ^ 2 - 1| / 2 + ‖s‖ ^ 4 * (∑ a, u a ^ 4) / 6) := by
  have e : ∑ ε : ι → Bool, Complex.exp (s * ((∑ a, sign ε a * u a : ℝ) : ℂ) - s ^ 2 / 2) =
      2 ^ Fintype.card ι * (Complex.exp (s ^ 2 * ((∑ a, u a ^ 2 - 1 : ℝ) : ℂ) / 2) *
        ∏ a, (Complex.cosh (s * u a) * Complex.exp (-(s * u a) ^ 2 / 2))) := by
    simp only [sub_eq_add_neg, Complex.exp_add]
    rw [← sum_mul, sum_exp_sign, prod_mul_distrib, ← Complex.exp_sum, mul_assoc]
    congr 1
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    rw [mul_add, mul_sum, add_div, sum_div, add_right_comm, ← sum_add_distrib]
    rw [sum_eq_zero fun a _ => by ring]
    ring
  rw [e, norm_mul, norm_mul, norm_prod, norm_pow, Complex.norm_two, Real.exp_add]
  gcongr
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (le_of_eq ?_))
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs]
  · calc _ ≤ ∏ a, Real.exp (‖s * u a‖ ^ 4 / 6) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => herm_cosh _
      _ = _ := by
          rw [← Real.exp_sum]; congr 1
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          congr 2
          exact Even.pow_abs (by decide) _

lemma abs_sum_He_le (u : ι → ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    |∑ ε : ι → Bool, He' k (∑ a, sign ε a * u a)| ≤ k ! * (2 ^ Fintype.card ι *
      Real.exp (R ^ 2 * |∑ a, u a ^ 2 - 1| / 2 + R ^ 4 * (∑ a, u a ^ 4) / 6)) / R ^ k := by
  have hd : Differentiable ℂ fun s : ℂ =>
      ∑ ε : ι → Bool, Complex.exp (s * ((∑ a, sign ε a * u a : ℝ) : ℂ) - s ^ 2 / 2) := by fun_prop
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) k hR
    hd.diffContOnCl (C := 2 ^ Fintype.card ι *
      Real.exp (R ^ 2 * |∑ a, u a ^ 2 - 1| / 2 + R ^ 4 * (∑ a, u a ^ 4) / 6)) (fun z hz => by
        have : ‖z‖ = R := by simpa using hz
        rw [← this]; exact norm_gen_le u z)
  rw [iteratedDeriv_gen] at hc
  have e : ∑ ε : ι → Bool, aeval (((∑ a, sign ε a * u a : ℝ) : ℂ) - 0) (hermite k) *
      Complex.exp (0 * ((∑ a, sign ε a * u a : ℝ) : ℂ) - 0 ^ 2 / 2) =
      ((∑ ε : ι → Bool, He' k (∑ a, sign ε a * u a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun ε _ => ?_
    have := Polynomial.aeval_algebraMap_apply ℂ (∑ a, sign ε a * u a : ℝ) (hermite k)
    simp only [Complex.coe_algebraMap] at this
    rw [sub_zero, this]
    simp [He']
  simp only [] at hc
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

theorem herm_l5 : HermSpec.L5 := by
  intro ι _ _ _ d U hU k R y hR
  have hH : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < √(k ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast k.factorial_pos)
  have hk2 : (k ! : ℝ) = √(k ! : ℝ) * √(k ! : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  set M := Real.exp (R ^ 2 * |HermSpec.mq 2 y - 1| / 2 + R ^ 4 * HermSpec.mq 4 y / (6 * Fintype.card ι))
    with hM
  have one : ∀ i, |average fun ε => h' k ((Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) i)| ≤ √(k ! : ℝ) * (R ^ k)⁻¹ * M := by
    intro i
    have hb := abs_sum_He_le (fun a => U a i * y a) k hR
    have h2 : ∑ a, (U a i * y a) ^ 2 = HermSpec.mq 2 y := by
      unfold HermSpec.mq; rw [sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_pow, hU.flat]; ring
    have h4 : ∑ a, (U a i * y a) ^ 4 = HermSpec.mq 4 y / Fintype.card ι := by
      unfold HermSpec.mq; rw [sum_div, sum_div]
      refine sum_congr rfl fun a _ => ?_
      have : U a i ^ 4 = (U a i ^ 2) ^ 2 := by ring
      rw [mul_pow, this, hU.flat]; field_simp
    have hz : ∀ ε : ι → Bool, (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) i = ∑ a, sign ε a * (U a i * y a) := by
      intro ε
      simp only [mulVec, dotProduct, transpose_apply, Graupel.Rejection.Abstract.flip]
      exact sum_congr rfl fun a _ => by ring
    have hE : R ^ 4 * (HermSpec.mq 4 y / Fintype.card ι) / 6 =
        R ^ 4 * HermSpec.mq 4 y / (6 * Fintype.card ι) := by field_simp
    simp only [h2, h4, hE] at hb
    rw [← hM] at hb
    unfold average h'
    simp only [hz]
    rw [← sum_div, abs_div, abs_div, abs_of_pos hk, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι),
      div_div, div_le_iff₀ (by positivity)]
    refine hb.trans (le_of_eq ?_)
    conv_lhs => rw [hk2]
    field_simp
  rw [herm_closed, abs_mul]
  unfold HermSpec.l5
  rw [← hM]
  calc |d k| * |∑ i, average fun ε => h' k ((Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) i)|
      ≤ |d k| * ∑ _i : ι, √(k ! : ℝ) * (R ^ k)⁻¹ * M := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => one i)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Mldsa.LawG
