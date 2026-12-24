import Graupel.Proof.GLawGLStepRM

open Finset

namespace Mldsa.LawG.Lb.LStepP

noncomputable def RM1v (gb cb zs ρ0 η ρ1 zh θ ε t1 Kx c3 kap bbm ρ2 sb qb : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) * Ct Kx sb +
  ((∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb *
        ((n * ρ2 * qb) ^ 2 + qb)) +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) * qb +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) * Ct Kx sb *
      ((Kx * ρ2 * qb) ^ 2 + qb)) +
  ρ1 ^ 2 * gb * Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2) +
  ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) * Real.exp (-(c3 * kap) + c3 ^ 2 / 2) +
  (1 + θ) * zh ^ 2 / (1 - cb - zs)

noncomputable def RM2v (gb cb zs ρ0 η ρ1 zh θ ε t1 Kx t c3 kap bbm ρ2 sb qb : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb *
      Real.exp ((n : ℝ) ^ 2 * qb / 2)) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) * Ct Kx sb *
      Real.exp (Kx ^ 2 * qb / 2) +
  ((∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * Ct n sb * P2u n t ρ2 qb) +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1)) *
      P2u 0 t ρ2 qb +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1))) * Ct Kx sb *
      P2u Kx t ρ2 qb) +
  ρ1 ^ 2 * gb * Real.exp (-(c3 * kap) + (c3 ^ 2 + c3 * bbm) / 2 + (c3 + bbm) ^ 2 * qb / (2 * bbm ^ 2)) +
  ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) * Real.exp (-(c3 * kap) + c3 ^ 2 / 2 + c3 ^ 2 * qb / (2 * bbm ^ 2)) +
  (1 + θ) * zh ^ 2 / (1 - cb - zs)

end Mldsa.LawG.Lb.LStepP
