import Graupel.Proof.GLawGLStepH
import Graupel.Proof.GLawGLStepM
import Graupel.Proof.GLawGLStepRM
import Graupel.Proof.GLawGLStepT
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def _root_.Graupel.Rejection.Abstract.Tests.base (A : Tests Y V Λ Ξ) : Acts Y V := ⟨A.v, A.supp, fun _ _ => 1 / 2, fun _ _ _ => 1 / 2⟩

namespace LStepP

variable (A : Tests Y V Λ Ξ) {ρ : ℝ} (j : J) (a : V)

lemma base_vt : A.base.vt ρ j a = vtL A ρ j a := rfl
lemma base_S (x : ι → ℝ) : A.base.S ρ j a x = A.theta ρ j a x := rfl

lemma S'_sq (hρ : 0 < ρ) (x : ι → ℝ) : A.theta' ρ j a x ^ 2 = (x ⬝ᵥ vtL A ρ j a) ^ 2 := by
  unfold Tests.theta' vtL
  rw [dotProduct_smul, smul_eq_mul]
  field_simp

variable {U : Type} (B : Acts Y U) (h0 : 0 < ρ) (h1 : ρ < 1) (b : U)
include h0 h1

lemma famE_test {w gb cb zs K t1 Kx : ℝ} {N : ℕ} (hN : 1 ≤ N) (hw : 0 < w) (hgb : 0 < gb)
    (hcb0 : 0 < cb) (hcb : cb < 1) (hz : zs < 1 - cb) (hK : 0 < K) (hr : gb * Real.exp t1 < 1) :
    ∃ Φ, Test Y j Φ
      (∑ n ∈ Icc 1 N, w * (K / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
          Ct 0 (ρ ^ 2 * normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
          Ct Kx (ρ ^ 2 * normSq (B.vt ρ j b)))
      (∑ n ∈ Icc 1 N, w * (K / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (B.vt ρ j b)) *
          Real.exp ((n : ℝ) ^ 2 * normSq (B.vt ρ j b) / 2) +
        w * (K / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
          Ct 0 (ρ ^ 2 * normSq (B.vt ρ j b)) * Real.exp ((0 : ℝ) ^ 2 * normSq (B.vt ρ j b) / 2) +
        w * (K / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
          Ct Kx (ρ ^ 2 * normSq (B.vt ρ j b)) * Real.exp (Kx ^ 2 * normSq (B.vt ρ j b) / 2)) ∧
      ∀ x, w * Fam gb cb zs K t1 Kx (B.S ρ j b x) N ≤ smooth ρ Φ x := by
  set κK := K / (1 - zs / (1 - cb)) with hκK
  have hq : 0 < 1 - cb := by linarith
  have hκ0 : 0 < κK := by
    have : zs / (1 - cb) < 1 := (div_lt_one hq).2 hz
    rw [hκK]; exact div_pos hK (by linarith)
  have hr0 : 0 < gb * Real.exp t1 := by positivity
  set R := (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) with hRd
  have hR : 0 < R := div_pos (pow_pos hr0 _) (by linarith)
  set Cc := cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1)) with hCcd
  have hCc : 0 < Cc := by have : 0 < cb ^ 2 / (1 - cb) := div_pos (by positivity) hq; positivity
  obtain ⟨t1T, t1x⟩ := exp_test B h0 h1 j b (Icc 1 N) (fun n => w * κK * gb ^ n) (fun n => (n : ℝ))
    (fun n _ => by positivity)
  obtain ⟨t2T, t2x⟩ := exp_test B h0 h1 j b (univ : Finset Unit) (fun _ => w * κK * R) (fun _ => 0)
    (fun _ _ => by positivity)
  obtain ⟨t3T, t3x⟩ := exp_test B h0 h1 j b (univ : Finset Unit) (fun _ => w * κK * Cc) (fun _ => Kx)
    (fun _ _ => by positivity)
  have p1 : 0 < ∑ n ∈ Icc 1 N, w * κK * gb ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
      Real.exp ((n : ℝ) ^ 2 * normSq (B.vt ρ j b) / 2) :=
    sum_pos (fun n _ => by positivity) ⟨1, by simp [hN]⟩
  have p2 : 0 < ∑ _i ∈ (univ : Finset Unit), w * κK * R * Real.exp (0 * (0 - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
      Real.exp ((0 : ℝ) ^ 2 * normSq (B.vt ρ j b) / 2) := by simp; positivity
  have p3 : 0 < ∑ _i ∈ (univ : Finset Unit), w * κK * Cc * Real.exp (Kx * (Kx - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
      Real.exp (Kx ^ 2 * normSq (B.vt ρ j b) / 2) := by simp; positivity
  refine ⟨_, test_mono (test_add (test_add t1T t2T p1 p2) t3T (add_pos p1 p2) p3) (le_of_eq ?_) (le_of_eq ?_),
    fun x => ?_⟩
  · beta_reduce
    simp only [univ_unique, sum_singleton, Ct]
  · beta_reduce
    simp only [univ_unique, sum_singleton, Ct]
  · rw [sm_add ((t1T.tame).add t2T.tame) t3T.tame, sm_add t1T.tame t2T.tame]
    have e1 := t1x x
    have e2 := t2x x
    have e3 := t3x x
    beta_reduce at e1 e2 e3 ⊢
    simp only [univ_unique, sum_singleton] at e2 e3 ⊢
    rw [← e1, ← e2, ← e3]
    have hs : ∑ i ∈ Icc 1 N, w * κK * gb ^ i * Real.exp (↑i * B.S ρ j b x) =
        w * κK * ∑ i ∈ Icc 1 N, gb ^ i * Real.exp (↑i * B.S ρ j b x) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    unfold Fam
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [← hκK, hs]
    refine le_of_eq ?_
    rw [← hRd, ← hCcd]
    ring

noncomputable def Pm (θ ρ q : ℝ) : ℝ := (θ * ρ ^ 2 * q) ^ 2 + q
noncomputable def P2 (θ t ρ q : ℝ) : ℝ := 2 / t ^ 2 *
  (Real.exp (-(t * (θ * (1 - ρ ^ 2) * q)) + ((θ + t) ^ 2 - θ ^ 2) * q / 2) * Real.exp ((θ + t) ^ 2 * q / 2) +
    Real.exp (t * (θ * (1 - ρ ^ 2) * q) + ((θ - t) ^ 2 - θ ^ 2) * q / 2) * Real.exp ((θ - t) ^ 2 * q / 2))

lemma famP_test {w gb cb zs K t1 Kx t : ℝ} {N : ℕ} (hN : 1 ≤ N) (hw : 0 < w) (hgb : 0 < gb)
    (hcb0 : 0 < cb) (hcb : cb < 1) (hz : zs < 1 - cb) (hK : 0 < K) (hr : gb * Real.exp t1 < 1) (ht : 0 < t) :
    ∃ Φ, Test Y j Φ
      (∑ n ∈ Icc 1 N, w * (K / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (B.vt ρ j b)) *
          Pm n ρ (normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
          Ct 0 (ρ ^ 2 * normSq (B.vt ρ j b)) * Pm 0 ρ (normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
          Ct Kx (ρ ^ 2 * normSq (B.vt ρ j b)) * Pm Kx ρ (normSq (B.vt ρ j b)))
      (∑ n ∈ Icc 1 N, w * (K / (1 - zs / (1 - cb))) * gb ^ n * Ct n (ρ ^ 2 * normSq (B.vt ρ j b)) *
          P2 n t ρ (normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
          Ct 0 (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 0 t ρ (normSq (B.vt ρ j b)) +
        w * (K / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) *
          Ct Kx (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 Kx t ρ (normSq (B.vt ρ j b))) ∧
      ∀ x, w * Fam gb cb zs K t1 Kx (B.S ρ j b x) N * (x ⬝ᵥ B.vt ρ j b) ^ 2 ≤ smooth ρ Φ x := by
  set κK := K / (1 - zs / (1 - cb)) with hκK
  have hq : 0 < 1 - cb := by linarith
  have hκ0 : 0 < κK := by
    have : zs / (1 - cb) < 1 := (div_lt_one hq).2 hz
    rw [hκK]; exact div_pos hK (by linarith)
  have hr0 : 0 < gb * Real.exp t1 := by positivity
  set R := (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) with hRd
  have hR : 0 < R := div_pos (pow_pos hr0 _) (by linarith)
  set Cc := cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1)) with hCcd
  have hCc : 0 < Cc := by have : 0 < cb ^ 2 / (1 - cb) := div_pos (by positivity) hq; positivity
  obtain ⟨t1T, t1x⟩ := poly_test B h0 h1 j b (Icc 1 N) ⟨1, by simp [hN]⟩ (fun n => w * κK * gb ^ n)
    (fun n => (n : ℝ)) (fun n _ => by positivity) ht
  obtain ⟨t2T, t2x⟩ := poly_test B h0 h1 j b (univ : Finset Unit) univ_nonempty (fun _ => w * κK * R)
    (fun _ => 0) (fun _ _ => by positivity) ht
  obtain ⟨t3T, t3x⟩ := poly_test B h0 h1 j b (univ : Finset Unit) univ_nonempty (fun _ => w * κK * Cc)
    (fun _ => Kx) (fun _ _ => by positivity) ht
  have pos2 : ∀ θ' : ℝ, 0 < P2 θ' t ρ (normSq (B.vt ρ j b)) := fun θ' => by unfold P2; positivity
  have p1 : 0 < ∑ n ∈ Icc 1 N, w * κK * gb ^ n * Ct n (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 n t ρ (normSq (B.vt ρ j b)) :=
    sum_pos (fun n _ => by have := pos2 n; unfold Ct; positivity) ⟨1, by simp [hN]⟩
  have p2 : 0 < w * κK * R * Ct 0 (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 0 t ρ (normSq (B.vt ρ j b)) := by
    have := pos2 0; unfold Ct; positivity
  have p3 : 0 < w * κK * Cc * Ct Kx (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 Kx t ρ (normSq (B.vt ρ j b)) := by
    have := pos2 Kx; unfold Ct; positivity
  have q1 : ∀ (T : Finset ℕ) (k : ℕ → ℝ) (θ : ℕ → ℝ), ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) * 2 / t ^ 2 *
      (Real.exp (-(t * (θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b))) + ((θ i + t) ^ 2 - θ i ^ 2) * normSq (B.vt ρ j b) / 2) *
          Real.exp ((θ i + t) ^ 2 * normSq (B.vt ρ j b) / 2) +
        Real.exp (t * (θ i * (1 - ρ ^ 2) * normSq (B.vt ρ j b)) + ((θ i - t) ^ 2 - θ i ^ 2) * normSq (B.vt ρ j b) / 2) *
          Real.exp ((θ i - t) ^ 2 * normSq (B.vt ρ j b) / 2)) =
      ∑ i ∈ T, k i * Ct (θ i) (ρ ^ 2 * normSq (B.vt ρ j b)) * P2 (θ i) t ρ (normSq (B.vt ρ j b)) :=
    fun T k θ => sum_congr rfl fun i _ => by unfold Ct P2; ring
  have q2 : ∀ (T : Finset ℕ) (k : ℕ → ℝ) (θ : ℕ → ℝ), ∑ i ∈ T, k i * Real.exp (θ i * (θ i - 1) * (ρ ^ 2 * normSq (B.vt ρ j b)) / 2) *
      ((θ i * ρ ^ 2 * normSq (B.vt ρ j b)) ^ 2 + normSq (B.vt ρ j b)) =
      ∑ i ∈ T, k i * Ct (θ i) (ρ ^ 2 * normSq (B.vt ρ j b)) * Pm (θ i) ρ (normSq (B.vt ρ j b)) :=
    fun T k θ => sum_congr rfl fun i _ => by unfold Ct Pm; ring
  rw [q1, q2] at t1T
  have t2T' := t2T
  have t3T' := t3T
  simp only [univ_unique, sum_singleton] at t2T' t3T'
  refine ⟨_, test_mono (test_add (test_add t1T t2T' p1 (by positivity))
      t3T' (add_pos p1 (by positivity)) (by positivity)) (le_of_eq ?_) (le_of_eq ?_), fun x => ?_⟩
  · unfold Ct Pm; ring
  · unfold Ct P2; ring
  · rw [sm_add ((t1T.tame).add t2T'.tame) t3T'.tame, sm_add t1T.tame t2T'.tame]
    have e1 := t1x x
    have e2 := t2x x
    have e3 := t3x x
    beta_reduce at e1 e2 e3 ⊢
    simp only [univ_unique, sum_singleton] at e2 e3 ⊢
    have hs : ∑ i ∈ Icc 1 N, w * κK * gb ^ i * Real.exp (↑i * B.S ρ j b x) * (x ⬝ᵥ B.vt ρ j b) ^ 2 =
        w * κK * (∑ i ∈ Icc 1 N, gb ^ i * Real.exp (↑i * B.S ρ j b x)) * (x ⬝ᵥ B.vt ρ j b) ^ 2 := by
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [hs] at e1
    unfold Fam
    rw [← hκK]
    rw [show Real.exp (0 * B.S ρ j b x) = 1 by simp, mul_one] at e2
    rw [← hRd, ← hCcd]
    nlinarith [e1, e2, e3]

lemma Ct_mono {θ s sb : ℝ} (hθ : 0 ≤ θ * (θ - 1)) (hs : s ≤ sb) : Ct θ s ≤ Ct θ sb := by
  unfold Ct; exact Real.exp_le_exp.2 (by nlinarith)

lemma Ct_nat_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma P2_le {θ t ρ q qb : ℝ} (hθ : 0 ≤ θ) (ht : 0 < t) (hφ : 0 ≤ 1 - ρ ^ 2) (hq : 0 ≤ q) (hqb : q ≤ qb) :
    P2 θ t ρ q ≤ P2u θ t (ρ ^ 2) qb := by
  unfold P2 P2u
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ t * (θ * (1 - ρ ^ 2) * q) := by positivity
    have h2 : 0 ≤ (θ + t) ^ 2 - θ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hqb h2, mul_le_mul_of_nonneg_left hqb (sq_nonneg (θ + t))]
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : t * (θ * (1 - ρ ^ 2) * q) ≤ t * (θ * (1 - ρ ^ 2) * qb) := by
      have : 0 ≤ t * (θ * (1 - ρ ^ 2)) := by positivity
      nlinarith
    have h2 : ((θ - t) ^ 2 - θ ^ 2) * q / 2 ≤ max ((θ - t) ^ 2 - θ ^ 2) 0 * qb / 2 := by
      have k := le_max_left ((θ - t) ^ 2 - θ ^ 2) 0
      have k0 := le_max_right ((θ - t) ^ 2 - θ ^ 2) 0
      nlinarith [mul_le_mul_of_nonneg_right k hq, mul_le_mul_of_nonneg_left hqb k0]
    nlinarith [mul_le_mul_of_nonneg_left hqb (sq_nonneg (θ - t))]

end LStepP

end Mldsa.LawG.Lb
