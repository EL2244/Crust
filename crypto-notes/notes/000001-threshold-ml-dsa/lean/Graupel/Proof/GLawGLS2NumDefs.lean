import Mathlib

open Finset
open scoped Nat

namespace Mldsa.LawG.Lb.LNum2P

def RM1c {K : Type} [Field K] (gb cb zs ρ0 η ρ1 zh θ ε Kx ρ2 qb : K) (C : ℕ → K) (e1 eK cK e3 e4 : K)
    (N : ℕ) : K :=
  (∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * C n) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * e1) ^ (N + 1) / (1 - gb * e1)) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * eK) * cK +
  ((∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * C n *
        (((n : K) * ρ2 * qb) ^ 2 + qb)) +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * e1) ^ (N + 1) / (1 - gb * e1)) * qb +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * eK) * cK *
      ((Kx * ρ2 * qb) ^ 2 + qb)) +
  ρ1 ^ 2 * gb * e3 +
  ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) * e4 +
  (1 + θ) * zh ^ 2 / (1 - cb - zs)

def RM2c {K : Type} [Field K] (gb cb zs ρ0 η ρ1 zh θ ε : K) (D P : ℕ → K) (e1 eK DK P0 PK e3 e4 : K)
    (N : ℕ) : K :=
  (∑ n ∈ Icc 1 N, (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * D n) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * e1) ^ (N + 1) / (1 - gb * e1)) +
    (1 + 1 / ε) * ρ0 ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * eK) * DK +
  ((∑ n ∈ Icc 1 N, (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * gb ^ n * P n) +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * ((gb * e1) ^ (N + 1) / (1 - gb * e1)) * P0 +
    (1 + ε) * η ^ 2 * ((1 + 1 / θ) / (1 - zs / (1 - cb))) * (cb ^ 2 / (1 - cb) * eK) * PK) +
  ρ1 ^ 2 * gb * e3 +
  ρ1 ^ 2 * ((1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) * e4 +
  (1 + θ) * zh ^ 2 / (1 - cb - zs)

end Mldsa.LawG.Lb.LNum2P
