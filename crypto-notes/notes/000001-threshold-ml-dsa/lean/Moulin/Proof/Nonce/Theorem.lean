import Moulin.Proof.Nonce.Claim
import Moulin.Proof.Nonce.Mix
import Moulin.Proof.Nonce.Tab
import Moulin.Proof.Nonce.TheoremOf
import Moulin.Proof.Renyi.AdGate
import Moulin.Proof.Renyi.AdStepH2

open MeasureTheory Finset
open scoped ENNReal

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma s0q_eq : s0q = C2.Cl.s0q := rfl
lemma sigq_eq : sigq = C2.Cl.sigq := rfl
lemma epsq_eq : epsq = C2.Cl.epsq := rfl

lemma stepB : C2.StepB StepP.cH :=
  ⟨by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.bq], by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.gamq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.om1q], by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.psi1q],
    by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.mu1q], by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m1cq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m2cq], by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m1rq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m2rq], by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m1tq],
    by norm_num [StepP.cH], by norm_num [StepP.cH, C2.Cl.m2tq]⟩

theorem theoremG_k21 : TheoremG := by
  intro ι J Act _ _ _ _ _ Y U A bb Smax cap ρ0 hH hU hJ hb0 hb h9 hcap h0 h1 hG
  rw [s0q_eq, sigq_eq, epsq_eq]
  exact theoremG_k21_of dbh hH hU hJ h0 h1 (hG.mono le_rfl le_rfl (by norm_num)) stepB
    (StepP.stepMoulinTracked' (Real.sqrt_pos.2 (by norm_num)) rho_sq hb0 (by linarith) h9 hcap h0
      (h1.trans (by norm_num)) hG)

theorem flat_mixer : Flat mixer := flat_Hd

theorem scale : 11264 * σ ^ 2 = alpha := by rw [σ_sq]; unfold V4 alpha; norm_num

theorem nonce : Nonce := by
  intro ε ω g
  have e : √alpha = √11264 * σ := by
    rw [← scale, Real.sqrt_mul (by norm_num), Real.sqrt_sq σ_pos.le]
  show rho * (sgn ε g * ∑ h, ((√11264 : ℝ)⁻¹ * (Hd g h : ℤ)) * ((tv (ω h) : ℝ) / σ)) = _
  rw [e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

lemma pow_le_of_small {s x y k : ℝ} {Q a : ℕ} (hs : 0 ≤ s) (h1 : s ≤ 1 + x) (h2 : x * Q ≤ a * y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hk : 1 + y + y ^ 2 ≤ k) : s ^ Q ≤ k ^ a := by
  have e1 : s ≤ Real.exp x := h1.trans (by linarith [Real.add_one_le_exp x])
  have e2 : Real.exp y ≤ k := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
    linarith [(abs_le.1 h).2]
  calc s ^ Q ≤ Real.exp x ^ Q := pow_le_pow_left₀ hs e1 _
    _ = Real.exp (Q * x) := (Real.exp_nat_mul x Q).symm
    _ ≤ Real.exp (a * y) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp y ^ a := Real.exp_nat_mul y a
    _ ≤ k ^ a := pow_le_pow_left₀ (Real.exp_pos _).le e2 _

lemma one_le_s0 : (1 : ℝ) ≤ s0q := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ s0q)
lemma one_le_sig : (1 : ℝ) ≤ sigq := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ sigq)
lemma eps_nonneg : (0 : ℝ) ≤ epsq := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ epsq)

lemma sized_of {Q : ℕ} {k e y : ℝ} (hk0 : 0 ≤ k) (hx : 33 / 2 / 2 ^ 64 * (Q : ℝ) ≤ (512 : ℕ) * y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hk : 1 + y + y ^ 2 ≤ k) (he : (Q : ℝ) * epsq ≤ e) : Sized Q k e := by
  intro nb M hM
  have a3 : (s0q : ℝ) * sigq ≤ 1 + 33 / 2 / 2 ^ 64 := by
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : s0q * sigq ≤ 1 + 33 / 2 / 2 ^ 64)
    push_cast at this; exact this
  obtain ⟨b1, b2⟩ := factor_le (eps := (epsq : ℝ)) (k := k) (a := 512) (nb := nb) (by norm_num)
    one_le_s0 one_le_sig hk0 hM
    (pow_le_of_small (mul_nonneg (zero_le_one.trans one_le_s0) (zero_le_one.trans one_le_sig)) a3 hx hy0 hy1 hk)
  refine ⟨b1, b2.trans ?_⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal he

theorem numbers : Numbers := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · refine sized_of (y := 33 / 16384) (by norm_num) (by push_cast; norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : 2 ^ 60 * epsq ≤ 1 / 2 ^ 139)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    push_cast at this
    exact this
  · refine sized_of (y := 33 / 1024) (by norm_num) (by push_cast; norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : 2 ^ 64 * epsq ≤ 1 / 2 ^ 135)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    push_cast at this
    exact this

end Moulin.Proof.Nonce
