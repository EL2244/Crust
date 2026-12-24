import Graupel.Proof.GLawGLS2NumDefs
import Graupel.Proof.GLawGLS2RM
import Graupel.Proof.GLawGLStepNumDefs

open Finset

namespace Mldsa.LawG.Lb.LNum2P
open Mldsa.LawG.Lb.LStepP Mldsa.LawG.Lb.LNumP

set_option maxHeartbeats 1600000 in
theorem RM1v_le {gb cb zs ρ0 η ρ1 zh θ ε t1 Kx c3 kap bbm ρ2 sb qb : ℝ} {N : ℕ} {C : ℕ → ℝ}
    {e1 eK cK e3 e4 : ℝ} (hgb : 0 ≤ gb) (hθ : 0 < θ) (hε : 0 < ε)
    (hK0 : 0 ≤ (1 + 1 / θ) / (1 - zs / (1 - cb))) (hK1 : 0 ≤ (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)))
    (hK2 : 0 ≤ cb ^ 2 / (1 - cb)) (hqb : 0 ≤ qb) (hg1 : gb * e1 < 1)
    (hC : ∀ n ∈ Icc 1 N, Ct n sb ≤ C n) (he1 : Real.exp t1 ≤ e1) (heK : Real.exp (-(Kx * t1)) ≤ eK)
    (hcK : Ct Kx sb ≤ cK) (he3 : Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2) ≤ e3)
    (he4 : Real.exp (-(c3 * kap) + c3 ^ 2 / 2) ≤ e4) :
    RM1v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx c3 kap bbm ρ2 sb qb N ≤
      RM1c gb cb zs ρ0 η ρ1 zh θ ε Kx ρ2 qb C e1 eK cK e3 e4 N := by
  unfold RM1v RM1c
  have hε1 : 0 ≤ 1 + 1 / ε := by positivity
  have hε2 : 0 ≤ 1 + ε := by positivity
  generalize 1 + 1 / ε = E1 at hε1 ⊢
  generalize 1 + ε = E2 at hε2 ⊢
  have hg := geo_le N hgb (Real.exp_pos t1).le he1 hg1
  have hct : ∀ n : ℕ, 0 ≤ Ct n sb := fun n => (Real.exp_pos _).le
  have hctK : 0 ≤ Ct Kx sb := (Real.exp_pos _).le
  have heK0 : 0 ≤ Real.exp (-(Kx * t1)) := (Real.exp_pos _).le
  have he30 : 0 ≤ Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2) := (Real.exp_pos _).le
  have he40 : 0 ≤ Real.exp (-(c3 * kap) + c3 ^ 2 / 2) := (Real.exp_pos _).le
  have hG10 : 0 ≤ (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) := by
    have : gb * Real.exp t1 ≤ gb * e1 := mul_le_mul_of_nonneg_left he1 hgb
    have : 0 < 1 - gb * Real.exp t1 := by linarith
    have := Real.exp_pos t1
    positivity
  generalize (1 + 1 / θ) / (1 - zs / (1 - cb)) = K0 at hK0 ⊢
  generalize (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) = K1 at hK1 ⊢
  generalize cb ^ 2 / (1 - cb) = K2 at hK2 ⊢
  generalize (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) = G1 at hg hG10 ⊢
  generalize (gb * e1) ^ (N + 1) / (1 - gb * e1) = G2 at hg ⊢
  have hG20 : 0 ≤ G2 := hG10.trans hg
  have heKp : 0 ≤ eK := heK0.trans heK
  have s1 : ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * Ct n sb ≤
      ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * C n :=
    sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hC n hn) (by positivity)
  have s2 : ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * Ct n sb * (((n : ℝ) * ρ2 * qb) ^ 2 + qb) ≤
      ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * C n * (((n : ℝ) * ρ2 * qb) ^ 2 + qb) :=
    sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hC n hn) (by positivity)) (by positivity)
  generalize ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * Ct n sb = S1 at s1 ⊢
  generalize ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * C n = S1' at s1 ⊢
  generalize ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * Ct n sb * (((n : ℝ) * ρ2 * qb) ^ 2 + qb) = S2 at s2 ⊢
  generalize ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * C n * (((n : ℝ) * ρ2 * qb) ^ 2 + qb) = S2' at s2 ⊢
  gcongr

set_option maxHeartbeats 1600000 in
theorem RM2v_le {gb cb zs ρ0 η ρ1 zh θ ε t1 Kx t c3 kap bbm ρ2 sb qb : ℝ} {N : ℕ} {D P : ℕ → ℝ}
    {e1 eK DK P0 PK e3 e4 : ℝ} (hgb : 0 ≤ gb) (hθ : 0 < θ) (hε : 0 < ε)
    (hK0 : 0 ≤ (1 + 1 / θ) / (1 - zs / (1 - cb))) (hK1 : 0 ≤ (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)))
    (hK2 : 0 ≤ cb ^ 2 / (1 - cb)) (hg1 : gb * e1 < 1)
    (hD : ∀ n ∈ Icc 1 N, Ct n sb * Real.exp ((n : ℝ) ^ 2 * qb / 2) ≤ D n)
    (hP : ∀ n ∈ Icc 1 N, Ct n sb * P2u n t ρ2 qb ≤ P n)
    (he1 : Real.exp t1 ≤ e1) (heK : Real.exp (-(Kx * t1)) ≤ eK)
    (hDK : Ct Kx sb * Real.exp (Kx ^ 2 * qb / 2) ≤ DK) (hP0 : P2u 0 t ρ2 qb ≤ P0)
    (hPK : Ct Kx sb * P2u Kx t ρ2 qb ≤ PK) (hP00 : 0 ≤ P2u 0 t ρ2 qb)
    (he3 : Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2 + (c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2)) ≤ e3)
    (he4 : Real.exp (-(c3 * kap) + c3 ^ 2 / 2 + c3 ^ 2 * qb / (2 * bbm ^ 2)) ≤ e4) :
    RM2v gb cb zs ρ0 η ρ1 zh θ ε t1 Kx t c3 kap bbm ρ2 sb qb N ≤
      RM2c gb cb zs ρ0 η ρ1 zh θ ε D P e1 eK DK P0 PK e3 e4 N := by
  unfold RM2v RM2c
  have hε1 : 0 ≤ 1 + 1 / ε := by positivity
  have hε2 : 0 ≤ 1 + ε := by positivity
  generalize 1 + 1 / ε = E1 at hε1 ⊢
  generalize 1 + ε = E2 at hε2 ⊢
  have hg := geo_le N hgb (Real.exp_pos t1).le he1 hg1
  have heK0 : 0 ≤ Real.exp (-(Kx * t1)) := (Real.exp_pos _).le
  have hG10 : 0 ≤ (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) := by
    have : gb * Real.exp t1 ≤ gb * e1 := mul_le_mul_of_nonneg_left he1 hgb
    have : 0 < 1 - gb * Real.exp t1 := by linarith
    have := Real.exp_pos t1
    positivity
  have hDK0 : 0 ≤ Ct Kx sb * Real.exp (Kx ^ 2 * qb / 2) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hPK0 : 0 ≤ Ct Kx sb * P2u Kx t ρ2 qb := by
    unfold P2u Ct; positivity
  generalize (1 + 1 / θ) / (1 - zs / (1 - cb)) = K0 at hK0 ⊢
  generalize (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) = K1 at hK1 ⊢
  generalize cb ^ 2 / (1 - cb) = K2 at hK2 ⊢
  generalize (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) = G1 at hg hG10 ⊢
  generalize (gb * e1) ^ (N + 1) / (1 - gb * e1) = G2 at hg ⊢
  have hG20 : 0 ≤ G2 := hG10.trans hg
  have heKp : 0 ≤ eK := heK0.trans heK
  have s1 : ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * Ct n sb * Real.exp ((n : ℝ) ^ 2 * qb / 2) ≤
      ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * D n :=
    sum_le_sum fun n hn => by
      rw [mul_assoc (E1 * ρ0 ^ 2 * K0 * gb ^ n)]
      exact mul_le_mul_of_nonneg_left (hD n hn) (by positivity)
  have s2 : ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * Ct n sb * P2u n t ρ2 qb ≤
      ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * P n :=
    sum_le_sum fun n hn => by
      rw [mul_assoc (E2 * η ^ 2 * K0 * gb ^ n)]
      exact mul_le_mul_of_nonneg_left (hP n hn) (by positivity)
  generalize ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * Ct n sb * Real.exp ((n : ℝ) ^ 2 * qb / 2) = S1 at s1 ⊢
  generalize ∑ n ∈ Icc 1 N, E1 * ρ0 ^ 2 * K0 * gb ^ n * D n = S1' at s1 ⊢
  generalize ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * Ct n sb * P2u n t ρ2 qb = S2 at s2 ⊢
  generalize ∑ n ∈ Icc 1 N, E2 * η ^ 2 * K0 * gb ^ n * P n = S2' at s2 ⊢
  have t1' : K2 * Real.exp (-(Kx * t1)) * Ct Kx sb * Real.exp (Kx ^ 2 * qb / 2) ≤ K2 * eK * DK := by
    rw [mul_assoc (K2 * Real.exp (-(Kx * t1)))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left heK hK2) hDK hDK0 (by positivity)
  have t2' : K2 * Real.exp (-(Kx * t1)) * Ct Kx sb * P2u Kx t ρ2 qb ≤ K2 * eK * PK := by
    rw [mul_assoc (K2 * Real.exp (-(Kx * t1)))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left heK hK2) hPK hPK0 (by positivity)
  have e1' : E1 * ρ0 ^ 2 * K0 * (K2 * Real.exp (-(Kx * t1))) * Ct Kx sb * Real.exp (Kx ^ 2 * qb / 2) =
      E1 * ρ0 ^ 2 * K0 * (K2 * Real.exp (-(Kx * t1)) * Ct Kx sb * Real.exp (Kx ^ 2 * qb / 2)) := by ring
  have e2' : E2 * η ^ 2 * K0 * (K2 * Real.exp (-(Kx * t1))) * Ct Kx sb * P2u Kx t ρ2 qb =
      E2 * η ^ 2 * K0 * (K2 * Real.exp (-(Kx * t1)) * Ct Kx sb * P2u Kx t ρ2 qb) := by ring
  have e3' : E1 * ρ0 ^ 2 * K0 * (K2 * eK) * DK = E1 * ρ0 ^ 2 * K0 * (K2 * eK * DK) := by ring
  have e4' : E2 * η ^ 2 * K0 * (K2 * eK) * PK = E2 * η ^ 2 * K0 * (K2 * eK * PK) := by ring
  rw [e1', e2', e3', e4']
  have he30 := Real.exp_pos (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2 + (c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2))
  gcongr

end Mldsa.LawG.Lb.LNum2P
