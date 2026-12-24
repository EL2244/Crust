import Graupel.Proof.GLawGLS2A
import Graupel.Proof.GLawGLS2B
import Graupel.Proof.GLawGLS2RM
import Graupel.Proof.GLawGLStepI
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ] (A : Tests Y V Λ Ξ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
  (j : J) (a : V)
include h0 h1

lemma rho_test2 {Smax cb zs gb ρ0 η ρ1 zh θ ε t1 Kx l3 t : ℝ} {N : ℕ} (hN : 1 ≤ N) (hgb : 0 < gb)
    (hcb0 : 0 < cb) (hcb : cb < 1) (hzs : 0 ≤ zs) (hz : zs < 1 - cb) (hθ : 0 < θ) (hε : 0 < ε) (hKx : 0 ≤ Kx)
    (hl3 : 0 ≤ l3) (hr : gb * Real.exp t1 < 1) (hρ0 : 0 < ρ0) (hη : 0 < η) (hρ1 : 0 < ρ1) (hzh : 0 < zh)
    (ht : 0 < t) :
    ∃ Φ, Test Y j Φ
      ((∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
            Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) +
          (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
            Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) +
          (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
            Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a))) +
        (∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
            Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Pm n ρ (normSq (vtL A ρ j a)) +
          (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
            Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) * Pm 0 ρ (normSq (vtL A ρ j a)) +
          (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
            Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) * Pm Kx ρ (normSq (vtL A ρ j a))) +
        ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * gb * Ct (l3 + 1) (ρ ^ 2 * normSq (vtL A ρ j a)) +
        ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) *
          Ct l3 (ρ ^ 2 * normSq (vtL A ρ j a)) +
        (1 + θ) * zh ^ 2 / (1 - cb - zs))
      ((∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
            Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) +
          (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
            Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((0 : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) +
          (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
            Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp (Kx ^ 2 * normSq (vtL A ρ j a) / 2)) +
        (∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
            Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 n t ρ (normSq (vtL A ρ j a)) +
          (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
            Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 0 t ρ (normSq (vtL A ρ j a)) +
          (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
            Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 Kx t ρ (normSq (vtL A ρ j a))) +
        ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * gb * Ct (l3 + 1) (ρ ^ 2 * normSq (vtL A ρ j a)) *
          Real.exp ((l3 + 1) ^ 2 * normSq (vtL A ρ j a) / 2) +
        ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) *
          Ct l3 (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp (l3 ^ 2 * normSq (vtL A ρ j a) / 2) +
        (1 + θ) * zh ^ 2 / (1 - cb - zs)) ∧
      ∀ x, kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a x ≤ smooth ρ Φ x := by
  have hK : 0 < 1 + 1 / θ := by have := one_div_pos.2 hθ; linarith
  have hq : 0 < 1 - cb - zs := by linarith
  obtain ⟨Φa, ta, xa⟩ := famE_test (B := A.base) (h0 := h0) (h1 := h1) (j := j) (b := a) (w := (1 + 1 / ε) * ρ0 ^ 2) (K := 1 + 1 / θ) (t1 := t1) (Kx := Kx)
    (zs := zs) hN (by positivity) hgb hcb0 hcb hz hK hr
  obtain ⟨Φb, tb, xb⟩ := famP_test (B := A.base) (h0 := h0) (h1 := h1) (j := j) (b := a) (w := (1 + ε) * η ^ 2) (K := 1 + 1 / θ) (t1 := t1) (Kx := Kx)
    (zs := zs) (t := t) hN (by positivity) hgb hcb0 hcb hz hK hr ht
  obtain ⟨tc, xc⟩ := exp_test A.base h0 h1 j a (univ : Finset Unit)
    (fun _ => ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * gb) (fun _ => l3 + 1) (fun _ _ => by positivity)
  obtain ⟨td, xd⟩ := exp_test A.base h0 h1 j a (univ : Finset Unit)
    (fun _ => ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)))) (fun _ => l3)
    (fun _ _ => by have : 0 < cb ^ 2 / (1 - cb - zs) := div_pos (by positivity) hq; positivity)
  obtain ⟨te, xe⟩ := exp_test A.base h0 h1 j a (univ : Finset Unit)
    (fun _ => (1 + θ) * zh ^ 2 / (1 - cb - zs)) (fun _ => 0) (fun _ _ => by positivity)
  simp only [univ_unique, sum_singleton, base_vt] at tc td te
  have hr0 : 0 < gb * Real.exp t1 := by positivity
  have hR : 0 < (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) := div_pos (pow_pos hr0 _) (by linarith)
  have hκ : 0 < (1 + 1 / θ) / (1 - zs / (1 - cb)) := by
    have : zs / (1 - cb) < 1 := (div_lt_one (by linarith)).2 hz
    exact div_pos hK (by linarith)
  have hCc : 0 < cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1)) := by
    have : 0 < cb ^ 2 / (1 - cb) := div_pos (by positivity) (by linarith); positivity
  have pos2 : ∀ θ' : ℝ, 0 < P2 θ' t ρ (normSq (vtL A ρ j a)) := fun θ' => by unfold P2; positivity
  have pa : 0 < ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
        Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) +
      (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
        Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((0 : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) +
      (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
        Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp (Kx ^ 2 * normSq (vtL A ρ j a) / 2) := by
    have : 0 ≤ ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
        Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) :=
      sum_nonneg fun n _ => by unfold Ct; positivity
    unfold Ct; positivity
  have pb : 0 < ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
        Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 n t ρ (normSq (vtL A ρ j a)) +
      (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
        Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 0 t ρ (normSq (vtL A ρ j a)) +
      (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
        Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 Kx t ρ (normSq (vtL A ρ j a)) := by
    have : 0 ≤ ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
        Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 n t ρ (normSq (vtL A ρ j a)) :=
      sum_nonneg fun n _ => by have := pos2 n; unfold Ct; positivity
    have := pos2 0; have := pos2 Kx
    unfold Ct; positivity
  simp only [base_vt] at ta tb
  refine ⟨_, test_mono (test_add (test_add (test_add (test_add ta tb pa pb) tc (add_pos pa pb) (by positivity))
    td (by positivity) (by have : 0 < cb ^ 2 / (1 - cb - zs) := div_pos (by positivity) hq; positivity))
    te (by have : 0 < cb ^ 2 / (1 - cb - zs) := div_pos (by positivity) hq; positivity) (by positivity))
    (le_of_eq ?_) (le_of_eq ?_), fun x => ?_⟩
  · simp only [Ct, zero_mul, zero_div, Real.exp_zero, mul_one]
  · simp only [Ct, zero_mul, zero_div, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    try ring
  · have ea := xa x
    have eb := xb x
    have ec := xc x
    have ed := xd x
    have ee := xe x
    simp only [univ_unique, sum_singleton, base_S, base_vt] at ea eb ec ed ee
    rw [sm_add ((((ta.tame).add tb.tame).add tc.tame).add td.tame) te.tame,
      sm_add (((ta.tame).add tb.tame).add tc.tame) td.tame, sm_add ((ta.tame).add tb.tame) tc.tame,
      sm_add ta.tame tb.tame]
    have k := kap_le2 (S := A.theta ρ j a x) (S' := A.theta' ρ j a x) (Smax := Smax) (t1 := t1) (Kx := Kx) (l3 := l3)
      (ρ0 := ρ0) (η := η) (ρ1 := ρ1) (zh := zh) hN hgb hcb0.le hcb hzs hz hθ hε hKx hl3 hr
    unfold kapB2
    rw [S'_sq A j a h0] at k ⊢
    rw [show Real.exp (0 * A.theta ρ j a x) = 1 by simp, mul_one] at ee
    have e1 : Real.exp (-(l3 * Smax)) * (gb * Real.exp ((l3 + 1) * A.theta ρ j a x) +
        (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * Real.exp (l3 * A.theta ρ j a x)) =
        Real.exp (-(l3 * Smax)) * gb * Real.exp ((l3 + 1) * A.theta ρ j a x) +
        Real.exp (-(l3 * Smax)) * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) * Real.exp (l3 * A.theta ρ j a x) := by ring
    rw [mul_assoc (ρ1 ^ 2), e1] at k
    linarith [k, ea, eb, ec, ed, ee]

set_option maxHeartbeats 2000000 in
lemma rho_test_u2 {Smax cb zs gb ρ0 η ρ1 zh θ ε t1 Kx t c3 kap bb bbm sb qb : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hgb : 0 < gb) (hcb0 : 0 < cb) (hcb : cb < 1) (hzs : 0 ≤ zs) (hz : zs < 1 - cb) (hθ : 0 < θ) (hε : 0 < ε)
    (hKx : 1 ≤ Kx) (hc3 : 0 ≤ c3) (hr : gb * Real.exp t1 < 1) (hρ0 : 0 < ρ0) (hη : 0 < η) (hρ1 : 0 < ρ1)
    (hzh : 0 < zh) (ht : 0 < t) (hbb : 0 < bb) (hbbm : bb ≤ bbm) (hkap : kap * bb ≤ Smax)
    (hv : ρ ^ 2 * normSq (vtL A ρ j a) ≤ bb ^ 2) (hsb : bbm ^ 2 ≤ sb) (hqb : bbm ^ 2 ≤ qb * ρ ^ 2) :
    ∃ Φ, Test Y j Φ (RM1v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx c3 kap bbm (ρ ^ 2) sb qb N)
      (RM2v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx t c3 kap bbm (ρ ^ 2) sb qb N) ∧
      ∀ x, kapB2 ρ Smax cb zs gb ρ0 η ρ1 zh θ ε A j a x ≤ smooth ρ Φ x := by
  obtain ⟨Φ, hT, hx⟩ := rho_test2 (A := A) (h0 := h0) (h1 := h1) (j := j) (a := a) (Smax := Smax) (l3 := c3 / bb) (t := t) (Kx := Kx) (t1 := t1) (ε := ε) hN hgb hcb0 hcb hzs hz hθ hε
    (by linarith) (by positivity) hr hρ0 hη hρ1 hzh ht
  refine ⟨Φ, test_mono hT ?_ ?_, hx⟩
  all_goals
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have hq0 : 0 ≤ normSq (vtL A ρ j a) := by unfold normSq; positivity
    have hs : ρ ^ 2 * normSq (vtL A ρ j a) ≤ sb := hv.trans ((pow_le_pow_left₀ hbb.le hbbm 2).trans hsb)
    have hq : normSq (vtL A ρ j a) ≤ qb := by
      have : ρ ^ 2 * normSq (vtL A ρ j a) ≤ ρ ^ 2 * qb := by nlinarith [pow_le_pow_left₀ hbb.le hbbm 2]
      exact le_of_mul_le_mul_left this hρ2
    have hφ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hK : 0 < (1 + 1 / θ) / (1 - zs / (1 - cb)) := by
      have : zs / (1 - cb) < 1 := (div_lt_one (by linarith)).2 hz
      exact div_pos (by have := one_div_pos.2 hθ; linarith) (by linarith)
    have hR : 0 ≤ (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) :=
      div_nonneg (pow_nonneg (by positivity) _) (by linarith)
    have hCc : 0 ≤ cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le
    have hKx0 : 0 ≤ Kx * (Kx - 1) := by nlinarith
    have hl3 : 0 ≤ c3 / bb := by positivity
    have e1 : Real.exp (-(c3 / bb * Smax)) * Ct (c3 / bb + 1) (ρ ^ 2 * normSq (vtL A ρ j a)) ≤
        Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2) := by
      unfold Ct
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have k1 : c3 * kap ≤ c3 / bb * Smax := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hbb]; nlinarith
      have k2 : (c3 / bb + 1) * (c3 / bb + 1 - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2 ≤ (c3 ^ 2 + c3 * bbm) / 2 := by
        have : (c3 / bb + 1) * (c3 / bb + 1 - 1) * bb ^ 2 = c3 ^ 2 + c3 * bb := by field_simp; ring
        have k3 : 0 ≤ (c3 / bb + 1) * (c3 / bb + 1 - 1) := by ring_nf; positivity
        nlinarith [mul_le_mul_of_nonneg_left hv k3]
      linarith
    have e2 : Real.exp (-(c3 / bb * Smax)) * Ct (c3 / bb) (ρ ^ 2 * normSq (vtL A ρ j a)) ≤
        Real.exp (-(c3 * kap) + c3 ^ 2 / 2) := by
      unfold Ct
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have k1 : c3 * kap ≤ c3 / bb * Smax := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hbb]; nlinarith
      have k2 : c3 / bb * (c3 / bb - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2 ≤ c3 ^ 2 / 2 := by
        have : c3 / bb * (c3 / bb) * bb ^ 2 = c3 ^ 2 := by field_simp
        have k4 : c3 / bb * (c3 / bb - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) ≤ c3 / bb * (c3 / bb) * (ρ ^ 2 * normSq (vtL A ρ j a)) := by
          have : 0 ≤ ρ ^ 2 * normSq (vtL A ρ j a) := by positivity
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hl3 hl3)]
      linarith
    skip
  · unfold RM1v
    have c0 : Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) = 1 := by unfold Ct; simp
    simp only [c0, mul_one, Pm]
    have r1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ ρ1 ^ 2 * gb)
    have r2 := mul_le_mul_of_nonneg_left e2
      (by have : 0 ≤ cb ^ 2 / (1 - cb - zs) := div_nonneg (sq_nonneg _) (by linarith)
          have := one_div_pos.2 hθ; positivity : (0:ℝ) ≤ ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))))
    have s1 : ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) ≤
        ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (Ct_mono h0 h1 (θ := (n : ℝ)) (Ct_nat_nonneg h0 h1 n) hs) (by positivity)
    have s2 : ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) *
          ((n * ρ ^ 2 * normSq (vtL A ρ j a)) ^ 2 + normSq (vtL A ρ j a)) ≤
        ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb *
          ((n * ρ ^ 2 * qb) ^ 2 + qb) :=
      sum_le_sum fun n _ => by
        have a1 := Ct_mono h0 h1 (θ := (n : ℝ)) (Ct_nat_nonneg h0 h1 n) hs
        have a2 : (n * ρ ^ 2 * normSq (vtL A ρ j a)) ^ 2 + normSq (vtL A ρ j a) ≤ (n * ρ ^ 2 * qb) ^ 2 + qb := by
          have : n * ρ ^ 2 * normSq (vtL A ρ j a) ≤ n * ρ ^ 2 * qb := mul_le_mul_of_nonneg_left hq (by positivity)
          nlinarith [pow_le_pow_left₀ (by positivity) this 2]
        have a3 : 0 ≤ Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) := by unfold Ct; positivity
        have a4 : 0 ≤ (n * ρ ^ 2 * normSq (vtL A ρ j a)) ^ 2 + normSq (vtL A ρ j a) := by positivity
        have := mul_le_mul a1 a2 a4 (by unfold Ct; positivity)
        calc _ = (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
              (Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * ((n * ρ ^ 2 * normSq (vtL A ρ j a)) ^ 2 + normSq (vtL A ρ j a))) := by ring
          _ ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * (Ct n sb * ((n * ρ ^ 2 * qb) ^ 2 + qb)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have t1' := Ct_mono h0 h1 hKx0 hs
    have t2' : (Kx * ρ ^ 2 * normSq (vtL A ρ j a)) ^ 2 + normSq (vtL A ρ j a) ≤ (Kx * ρ ^ 2 * qb) ^ 2 + qb := by
      have : Kx * ρ ^ 2 * normSq (vtL A ρ j a) ≤ Kx * ρ ^ 2 * qb := mul_le_mul_of_nonneg_left hq (by positivity)
      nlinarith [pow_le_pow_left₀ (by positivity) this 2]
    have t3' : 0 ≤ Ct Kx (ρ ^ 2 * normSq (vtL A ρ j a)) := by unfold Ct; positivity
    have t4 := mul_le_mul t1' t2' (by positivity) (by unfold Ct; positivity)
    have u1 := mul_le_mul_of_nonneg_left t1' (by positivity : (0:ℝ) ≤ (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))))
    have u2 := mul_le_mul_of_nonneg_left t4 (by positivity : (0:ℝ) ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))))
    have u3 := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)))
    linarith [s1, s2, u1, u2, u3, r1, r2]
  · unfold RM2v
    have c0 : Ct 0 (ρ ^ 2 * normSq (vtL A ρ j a)) = 1 := by unfold Ct; simp
    have z0 : Real.exp ((0 : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) = 1 := by simp
    simp only [c0, z0, mul_one]
    have hqq : normSq (vtL A ρ j a) / bb ^ 2 ≤ qb / bbm ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos (hbb.trans_le hbbm) 2)]
      have k1 : normSq (vtL A ρ j a) * bbm ^ 2 * ρ ^ 2 ≤ bb ^ 2 * bbm ^ 2 := by nlinarith [pow_pos hbb 2]
      have k2 : bb ^ 2 * bbm ^ 2 ≤ bb ^ 2 * (qb * ρ ^ 2) := mul_le_mul_of_nonneg_left hqb (by positivity)
      nlinarith
    have f1 : Real.exp ((c3 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2) ≤ Real.exp ((c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      have e : (c3 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2 = (c3 + bb) ^ 2 * (normSq (vtL A ρ j a) / bb ^ 2) / 2 := by
        field_simp
      have e' : (c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2) = (c3 + bbm) ^ 2 * (qb / bbm ^ 2) / 2 := by
        field_simp
      rw [e, e']
      have k : (c3 + bb) ^ 2 ≤ (c3 + bbm) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have : 0 ≤ normSq (vtL A ρ j a) / bb ^ 2 := by positivity
      nlinarith [mul_le_mul k hqq this (by positivity)]
    have f2 : Real.exp ((c3 / bb) ^ 2 * normSq (vtL A ρ j a) / 2) ≤ Real.exp (c3 ^ 2 * qb / (2 * bbm ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      have e : (c3 / bb) ^ 2 * normSq (vtL A ρ j a) / 2 = c3 ^ 2 * (normSq (vtL A ρ j a) / bb ^ 2) / 2 := by
        field_simp
      have e' : c3 ^ 2 * qb / (2 * bbm ^ 2) = c3 ^ 2 * (qb / bbm ^ 2) / 2 := by field_simp
      rw [e, e']
      nlinarith [mul_le_mul_of_nonneg_left hqq (sq_nonneg c3)]
    have g1 : Real.exp (-(c3 / bb * Smax)) * Ct (c3 / bb + 1) (ρ ^ 2 * normSq (vtL A ρ j a)) *
        Real.exp ((c3 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2) ≤
        Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2 + (c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2)) := by
      rw [Real.exp_add]
      exact mul_le_mul e1 f1 (Real.exp_pos _).le (Real.exp_pos _).le
    have g2 : Real.exp (-(c3 / bb * Smax)) * Ct (c3 / bb) (ρ ^ 2 * normSq (vtL A ρ j a)) *
        Real.exp ((c3 / bb) ^ 2 * normSq (vtL A ρ j a) / 2) ≤
        Real.exp (-(c3 * kap) + c3 ^ 2 / 2 + c3 ^ 2 * qb / (2 * bbm ^ 2)) := by
      rw [Real.exp_add]
      exact mul_le_mul e2 f2 (Real.exp_pos _).le (Real.exp_pos _).le
    have r1 := mul_le_mul_of_nonneg_left g1 (by positivity : (0:ℝ) ≤ ρ1 ^ 2 * gb)
    have r2 := mul_le_mul_of_nonneg_left g2
      (by have : 0 ≤ cb ^ 2 / (1 - cb - zs) := div_nonneg (sq_nonneg _) (by linarith)
          have := one_div_pos.2 hθ; positivity : (0:ℝ) ≤ ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))))
    have s1 : ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
          Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) ≤
        ∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb *
          Real.exp ((n : ℝ) ^ 2 * qb / 2) :=
      sum_le_sum fun n _ => by
        have a1 := Ct_mono h0 h1 (θ := (n : ℝ)) (Ct_nat_nonneg h0 h1 n) hs
        have a2 : Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2) ≤ Real.exp ((n : ℝ) ^ 2 * qb / 2) :=
          Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ))])
        have := mul_le_mul a1 a2 (Real.exp_pos _).le (by unfold Ct; positivity)
        calc _ = (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
              (Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * Real.exp ((n : ℝ) ^ 2 * normSq (vtL A ρ j a) / 2)) := by ring
          _ ≤ (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
              (Ct n sb * Real.exp ((n : ℝ) ^ 2 * qb / 2)) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have s2 : ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
          Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 n t ρ (normSq (vtL A ρ j a)) ≤
        ∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb *
          P2u n t (ρ ^ 2) qb :=
      sum_le_sum fun n _ => by
        have a1 := Ct_mono h0 h1 (θ := (n : ℝ)) (Ct_nat_nonneg h0 h1 n) hs
        have a2 := P2_le h0 h1 (θ := (n : ℝ)) (by positivity) ht hφ hq0 hq
        have a3 : 0 ≤ P2 n t ρ (normSq (vtL A ρ j a)) := by unfold P2; positivity
        have := mul_le_mul a1 a2 a3 (by unfold Ct; positivity)
        calc _ = (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
              (Ct n (ρ ^ 2 * normSq (vtL A ρ j a)) * P2 n t ρ (normSq (vtL A ρ j a))) := by ring
          _ ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n *
              (Ct n sb * P2u n t (ρ ^ 2) qb) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have t1' := Ct_mono h0 h1 hKx0 hs
    have t5 : Real.exp (Kx ^ 2 * normSq (vtL A ρ j a) / 2) ≤ Real.exp (Kx ^ 2 * qb / 2) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg Kx)])
    have t6 := mul_le_mul t1' t5 (Real.exp_pos _).le (by unfold Ct; positivity)
    have t7 := P2_le h0 h1 (θ := Kx) (by linarith) ht hφ hq0 hq
    have t8 := mul_le_mul t1' t7 (by unfold P2; positivity) (by unfold Ct; positivity)
    have t9 := P2_le h0 h1 (θ := 0) le_rfl ht hφ hq0 hq
    have u1 := mul_le_mul_of_nonneg_left t6 (by positivity : (0:ℝ) ≤ (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))))
    have u2 := mul_le_mul_of_nonneg_left t8 (by positivity : (0:ℝ) ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))))
    have u3 := mul_le_mul_of_nonneg_left t9 (by positivity : (0:ℝ) ≤ (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) *
      ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)))
    linarith [s1, s2, u1, u2, u3, r1, r2]

end Mldsa.LawG.Lb.LStepP
