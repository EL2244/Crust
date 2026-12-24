import Mathlib
open Finset Real
open scoped ComplexOrder
namespace GaussianModPrime

section Prelim
variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]

/-- Fourier transform of a real weight at an additive character -/
noncomputable def ft (w : F → ℝ) (ψ : AddChar F ℂ) : ℂ := ∑ a, (w a : ℂ) * ψ a

lemma char_sum {I : Type*} (s : Finset I) (ψ : AddChar F ℂ) (f : I → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h, prod_insert h, AddChar.map_add_eq_mul, ih]

/-- Pr[sum_i c_i x_i = 0] >= 1/|F| for x_i iid of law w: any finite commutative ring, any weights of total mass 1 with nonnegative
Fourier transform, any coefficients. -/
theorem del_nonneg {I : Type*} [Fintype I] [DecidableEq I] (w : F → ℝ) (h1 : ∑ a, w a = 1)
    (hft : ∀ ψ, 0 ≤ ft w ψ) (c : I → F) :
    1 / (Fintype.card F : ℝ) ≤
      ∑ x : I → F, (∏ i, w (x i)) * (if ∑ i, c i * x i = 0 then 1 else 0) := by
  have hc : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  have key : (((∑ x : I → F, (∏ i, w (x i)) * (if ∑ i, c i * x i = 0 then 1 else 0))
      * (Fintype.card F : ℝ) : ℝ) : ℂ) = ∑ ψ : AddChar F ℂ, ∏ i, ft w (ψ.mulShift (c i)) := by
    have : ∀ ψ : AddChar F ℂ, ∏ i, ft w (ψ.mulShift (c i))
        = ∑ x : I → F, (∏ i, (w (x i) : ℂ)) * ψ (∑ i, c i * x i) := by
      intro ψ
      simp only [ft]
      rw [Finset.prod_univ_sum]
      simp only [Fintype.piFinset_univ]
      refine sum_congr rfl fun x _ => ?_
      rw [char_sum, ← prod_mul_distrib]
      simp [AddChar.mulShift_apply]
    simp_rw [this]
    rw [sum_comm]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, AddChar.sum_apply_eq_ite]
    split_ifs <;> simp
  have h0 : ∏ i, ft w ((0 : AddChar F ℂ).mulShift (c i)) = 1 := by
    refine prod_eq_one fun i _ => ?_
    simp only [ft, AddChar.mulShift_apply, AddChar.zero_apply, mul_one]
    exact_mod_cast h1
  have : (1:ℂ) ≤ ∑ ψ : AddChar F ℂ, ∏ i, ft w (ψ.mulShift (c i)) := by
    rw [← h0]
    exact single_le_sum (f := fun ψ : AddChar F ℂ => ∏ i, ft w (ψ.mulShift (c i)))
      (fun ψ _ => prod_nonneg fun i _ => hft _) (mem_univ _)
  rw [← key] at this
  exact_mod_cast this

lemma inversion (w : F → ℝ) (a : F) :
    ((w a * Fintype.card F : ℝ) : ℂ) = ∑ ψ : AddChar F ℂ, ft w ψ * ψ (-a) := by
  simp only [ft, sum_mul]
  rw [sum_comm]
  have : ∀ b : F, ∑ ψ : AddChar F ℂ, (w b : ℂ) * ψ b * ψ (-a)
      = if b = a then (w b : ℂ) * Fintype.card F else 0 := by
    intro b
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
    rw [← mul_sum, AddChar.sum_apply_eq_ite]
    simp [add_neg_eq_zero]
  simp_rw [this]
  simp

theorem le_zero_of_ft (w : F → ℝ) (hft : ∀ ψ, 0 ≤ ft w ψ) (a : F) : w a ≤ w 0 := by
  have hc : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ hc
  have h1 := congrArg Complex.re (inversion w a)
  have h2 := congrArg Complex.re (inversion w 0)
  rw [Complex.ofReal_re, Complex.re_sum] at h1 h2
  rw [h1, h2]
  refine sum_le_sum fun ψ _ => ?_
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (hft ψ)
  have hn : (ψ (-a)).re ≤ 1 := (Complex.re_le_norm _).trans (AddChar.norm_apply ψ _).le
  simp only [neg_zero, AddChar.map_zero_eq_one, mul_one, Complex.mul_re, ← hi]
  nlinarith
end Prelim

noncomputable def rho (s : ℝ) (n : ℤ) : ℝ := exp (-π * (n:ℝ)^2 / s^2)

/-- D_{Z,s} pushed forward to ZMod p -/
noncomputable def gw (s : ℝ) (p : ℕ) (a : ZMod p) : ℝ :=
  (∑' n : ℤ, if (n : ZMod p) = a then rho s n else 0) / ∑' n : ℤ, rho s n

lemma summ (a : ℝ) (ha : 0 < a) : Summable fun n : ℤ => exp (-π * a * (n:ℝ)^2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * a)).mpr (by simpa using ha)
  have := h.norm
  refine this.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp; ring

lemma rho_eq (s : ℝ) (n : ℤ) : rho s n = exp (-π * (1/s^2) * (n:ℝ)^2) := by
  unfold rho; congr 1; ring

lemma rho_summ {s : ℝ} (hs : 0 < s) : Summable (rho s) := by
  have := summ (1/s^2) (by positivity)
  exact this.congr fun n => (rho_eq s n).symm

lemma rho_pos (s : ℝ) (n : ℤ) : 0 < rho s n := exp_pos _

lemma rho_tsum_pos {s : ℝ} (hs : 0 < s) : 0 < ∑' n : ℤ, rho s n :=
  (rho_summ hs).tsum_pos (fun n => (rho_pos s n).le) 0 (rho_pos s 0)

lemma ite_summ {s : ℝ} (hs : 0 < s) (p : ℕ) (a : ZMod p) :
    Summable fun n : ℤ => if (n : ZMod p) = a then rho s n else 0 :=
  (rho_summ hs).of_nonneg_of_le (fun n => by split_ifs; exacts [(rho_pos s n).le, le_rfl])
    (fun n => by split_ifs; exacts [le_rfl, (rho_pos s n).le])

theorem gw_nonneg (s : ℝ) (p : ℕ) (a : ZMod p) : 0 ≤ gw s p a :=
  div_nonneg (tsum_nonneg fun n => by split_ifs; exacts [(rho_pos s n).le, le_rfl])
    (tsum_nonneg fun n => (rho_pos s n).le)

theorem gw_sum {s : ℝ} (hs : 0 < s) (p : ℕ) [NeZero p] : ∑ a, gw s p a = 1 := by
  unfold gw
  rw [← sum_div, ← Summable.tsum_finsetSum (fun a _ => ite_summ hs p a)]
  simp [(rho_tsum_pos hs).ne']

lemma theta_nonneg {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    0 ≤ ∑' n : ℤ, (rho s n : ℂ) * Complex.exp (θ * Complex.I) ^ n := by
  have ha : 0 < (((1/s^2 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (Complex.I * (θ / (2*π) : ℝ))
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have e1 : ∀ n : ℤ, (rho s n : ℂ) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-π * ((1/s^2 : ℝ):ℂ) * n^2 + 2 * π * (Complex.I * (θ / (2*π) : ℝ)) * n) := by
    intro n
    rw [rho_eq, Complex.exp_add, ← Complex.exp_int_mul]
    push_cast
    congr 2
    field_simp
  simp_rw [e1]
  rw [h]
  refine mul_nonneg ?_ (tsum_nonneg fun n => ?_)
  · have : (((1/s^2 : ℝ)) : ℂ) ^ (1/2 : ℂ) = (((1/s^2 : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [this]
    have : (0:ℝ) ≤ 1 / (1/s^2 : ℝ) ^ (1/2 : ℝ) := by positivity
    exact_mod_cast this
  · have : -(π:ℂ) / ((1/s^2 : ℝ):ℂ) * ((n:ℂ) + Complex.I * (Complex.I * (θ / (2*π) : ℝ)))^2
        = ((-π / (1/s^2) * ((n:ℝ) - θ / (2*π))^2 : ℝ) : ℂ) := by
      rw [← mul_assoc Complex.I, Complex.I_mul_I]; push_cast; ring
    rw [this, ← Complex.ofReal_exp]
    exact_mod_cast (exp_pos _).le

theorem gw_ft {s : ℝ} (hs : 0 < s) (p : ℕ) [NeZero p] (ψ : AddChar (ZMod p) ℂ) :
    0 ≤ ft (gw s p) ψ := by
  have h1 : ψ 1 = Complex.exp ((ψ 1).arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (ψ 1)
    rw [AddChar.norm_apply] at this
    simpa using this.symm
  have hn : ∀ n : ℤ, ψ (n : ZMod p) = Complex.exp ((ψ 1).arg * Complex.I) ^ n := by
    intro n
    rw [← h1, ← AddChar.map_zsmul_eq_zpow]; simp
  have : ft (gw s p) ψ = (∑' n : ℤ, (rho s n : ℂ) * ψ (n : ZMod p)) * ((1 / ∑' n : ℤ, rho s n : ℝ) : ℂ) := by
    unfold ft gw
    have : ∀ a : ZMod p, ((((∑' n : ℤ, if (n : ZMod p) = a then rho s n else 0) / ∑' n : ℤ, rho s n : ℝ)) : ℂ) * ψ a
       = (∑' n : ℤ, (((if (n : ZMod p) = a then rho s n else 0 : ℝ) : ℂ) * ψ a)) * ((1 / ∑' n : ℤ, rho s n : ℝ) : ℂ) := by
      intro a
      rw [tsum_mul_right, ← Complex.ofReal_tsum, div_eq_mul_one_div, Complex.ofReal_mul]; ring
    simp_rw [this]
    rw [← sum_mul, ← Summable.tsum_finsetSum
      (fun a _ => (Complex.summable_ofReal.mpr (ite_summ hs p a)).mul_right (ψ a))]
    congr 1
    refine tsum_congr fun n => ?_
    rw [sum_eq_single (n : ZMod p)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  rw [this]
  simp_rw [hn]
  refine mul_nonneg (theta_nonneg hs _) ?_
  have : (0:ℝ) ≤ 1 / ∑' n : ℤ, rho s n := (one_div_pos.mpr (rho_tsum_pos hs)).le
  exact_mod_cast this

theorem gw_le {s : ℝ} (hs : 0 < s) (p : ℕ) [NeZero p] (hp : s^2 ≤ p) (a : ZMod p) :
    gw s p a ≤ 1 / s := by
  refine (le_zero_of_ft _ (gw_ft hs p) a).trans ?_
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hinj : Function.Injective (fun k : ℤ => (p:ℤ) * k) := mul_right_injective₀ hp0
  have e1 : (∑' n : ℤ, if (n : ZMod p) = 0 then rho s n else 0) = ∑' k : ℤ, rho s (p * k) := by
    rw [← hinj.tsum_eq (f := fun n : ℤ => if (n : ZMod p) = 0 then rho s n else 0)]
    · simp
    · intro n hn
      have : (n : ZMod p) = 0 := by by_contra h; simp [h] at hn
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp this
      exact ⟨k, hk.symm⟩
  have e2 : ∑' n : ℤ, rho s n = s * ∑' n : ℤ, exp (-π * s^2 * (n:ℝ)^2) := by
    simp_rw [rho_eq]
    rw [Real.tsum_exp_neg_mul_int_sq (by positivity)]
    congr 1
    · rw [← Real.sqrt_eq_rpow, one_div (s^2), Real.sqrt_inv, Real.sqrt_sq hs.le]; simp
    · refine tsum_congr fun n => ?_
      congr 1; field_simp
  have e3 : ∑' k : ℤ, rho s (p * k) ≤ ∑' n : ℤ, exp (-π * s^2 * (n:ℝ)^2) := by
    refine Summable.tsum_le_tsum (fun k => ?_) ((rho_summ hs).comp_injective hinj)
      (summ _ (by positivity))
    unfold rho
    apply exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have h4 : (s^2)^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ (by positivity) hp 2
    have : 0 ≤ π * (k:ℝ)^2 * ((p:ℝ)^2 - (s^2)^2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  unfold gw
  rw [e1, div_le_div_iff₀ (rho_tsum_pos hs) hs, e2]
  nlinarith

/-- Pr[sum_i c_i x_i = 0] >= 1/p for x_i iid discrete Gaussian read mod p, any modulus p >= 1, any coefficient vector. -/
theorem gw_del {s : ℝ} (hs : 0 < s) (p : ℕ) [NeZero p] {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ZMod p) :
    1 / (p : ℝ) ≤
      ∑ x : I → ZMod p, (∏ i, gw s p (x i)) * (if ∑ i, c i * x i = 0 then 1 else 0) := by
  have := del_nonneg (gw s p) (gw_sum hs p) (gw_ft hs p) c
  rwa [ZMod.card] at this

end GaussianModPrime
#print axioms GaussianModPrime.del_nonneg
#print axioms GaussianModPrime.gw_nonneg
#print axioms GaussianModPrime.gw_sum
#print axioms GaussianModPrime.gw_ft
#print axioms GaussianModPrime.gw_le
#print axioms GaussianModPrime.gw_del
