import Graupel.Proof.Rejection.AdSpec

open Finset

namespace Mldsa.LawG.VC
open Mldsa.LawG.Ad (StepC NormC zOf xiSq)

structure Bd where
  (β gam ω1 ψ1 μ1 m1c m2c m1r m2r m1t m2t : ℚ)

structure StepLe (b : Bd) (c : StepC) : Prop where
  β0 : 0 ≤ c.β
  β1 : c.β ≤ (b.β : ℝ)
  gam0 : 0 ≤ c.gam
  gam1 : c.gam ≤ (b.gam : ℝ)
  ω0 : 1 ≤ c.ω1
  ω1 : c.ω1 ≤ (b.ω1 : ℝ)
  ψ0 : 0 ≤ c.ψ1
  ψ1 : c.ψ1 ≤ (b.ψ1 : ℝ)
  μ0 : 0 ≤ c.μ1
  μ1 : c.μ1 ≤ (b.μ1 : ℝ)
  m1c0 : 0 ≤ c.m1c
  m1c1 : c.m1c ≤ (b.m1c : ℝ)
  m2c0 : 0 ≤ c.m2c
  m2c1 : c.m2c ≤ (b.m2c : ℝ)
  m1r0 : 0 ≤ c.m1r
  m1r1 : c.m1r ≤ (b.m1r : ℝ)
  m2r0 : 0 ≤ c.m2r
  m2r1 : c.m2r ≤ (b.m2r : ℝ)
  m1t0 : 0 ≤ c.m1t
  m1t1 : c.m1t ≤ (b.m1t : ℝ)
  m2t0 : 0 ≤ c.m2t
  m2t1 : c.m2t ≤ (b.m2t : ℝ)

structure Dat (P : Type) where
  (η μ μχ ω eb mc sW χ α1 α2 α3 Lo sr s0 sig eps : ℚ)
  (tc tt : P → ℚ)
  ns : ℕ
  t : ℕ → P → ℚ
  Wc : ℕ → ℚ
  θ : ℕ → ℕ
  del : ℕ → ℚ
  (ch la lam2 ξ : ℕ → ℚ)
  qv : P → ℕ
  Nq : P → ℚ
  K1 : Finset ℕ
  n1 : ℕ → ℚ
  NA : ℚ
  (gb η1 m0 v0 : ℚ)

variable {P : Type} [Fintype P]

def Dq (τ m e : ℚ) : ℚ := (1 + (2 * τ + m) / (1 - τ)) * (1 + e) - 1

def Dat.tau (x : Dat P) (i : ℕ) : ℚ := ∑ π, x.t i π

def Dat.zq (x : Dat P) (t : P → ℚ) : ℚ :=
  ∑ π, (x.ω * x.Nq π) ^ x.qv π * ((1 + x.eb) / 2) / t π ^ (x.qv π - 1)

def xq (n H k : ℕ) (β gb gam ψ1 ch la lam2 nk : ℚ) : ℚ :=
  (1 + la) ^ n * lam2 ^ n * n *
    (β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) +
      (1 + 1 / la) * 17 * ψ1 ^ 2) * nk ^ 2

structure OK (n H a2 : ℕ) (b : Bd) (x : Dat P) : Prop where
  gb0 : 0 ≤ x.gb
  gb1 : x.gb < 1
  bs : 0 ≤ b.β ∧ 0 ≤ b.gam ∧ 0 ≤ b.ψ1 ∧ 0 ≤ b.μ1 ∧ 0 ≤ b.m1c ∧ 0 ≤ b.m2c ∧ 0 ≤ b.m1r ∧
    0 ≤ b.m2r ∧ 0 ≤ b.m1t ∧ 0 ≤ b.m2t
  signs : 0 ≤ x.mc ∧ 0 < x.NA ∧ 0 < x.sW ∧ 0 < x.μχ ∧ 0 < x.α1 ∧ 0 < x.α2 ∧ 0 < x.α3 ∧
    0 ≤ x.ω ∧ 0 ≤ x.eb ∧ 0 ≤ x.η
  q_pos : ∀ π, 1 ≤ x.qv π
  N_pos : ∀ π, 0 < x.Nq π
  hη1 : 0 ≤ x.η1 ∧ (1 + x.η1) ^ n ≤ 1 + x.η ∧ x.η + n * x.mc ≤ 1 / 2
  hμ : (1 + b.μ1) ^ n ≤ 1 + x.μ ∧ x.μ ≤ 1 / 4 ∧ 0 ≤ x.m0 ∧ 0 ≤ x.v0 ∧
    n * (2 * x.μ * (1 + x.μ) * x.m0 + (1 + x.μ) ^ 2 * x.v0) ≤ x.μχ ^ 2
  hω : b.ω1 ^ n ≤ x.ω ∧ 1 ≤ b.ω1
  heb : n * b.β ≤ 1 ∧ 1 + n * b.β + (n * b.β) ^ 2 / 2 + (n * b.β) ^ 3 / 6 + (n * b.β) ^ 4 * (5 / 96) ≤ x.eb
  tc_pos : ∀ π, 0 < x.tc π
  tt_pos : ∀ π, 0 < x.tt π
  tc_lt : x.μ + ∑ π, x.tc π < 1
  hmc : b.m1c * (1 + x.η) * (1 - x.μ + ∑ π, x.tc π) ≤ x.mc * (1 - x.η) * (1 - x.μ - ∑ π, x.tc π)
  t_pos : ∀ i ∈ range (x.ns + 1), ∀ π, 0 < x.t i π
  t_mono : ∀ i ∈ range x.ns, ∀ π, x.t i π ≤ x.t (i + 1) π
  W_mono : ∀ i ∈ range x.ns, x.Wc i ≤ x.Wc (i + 1)
  W_one : 1 ≤ x.Wc 0
  tau_lt : x.tau x.ns < 1 / 2
  hdel : ∀ i ∈ range (x.ns + 1), x.eb ^ (x.θ i * (x.θ i + 1) / 2) / x.Wc i ^ x.θ i +
    ∑ π, (x.Wc i * x.ω ^ (2 * x.qv π) + 1) * (x.Nq π / x.t i π) ^ (2 * x.qv π) ≤ x.del i
  hsW : x.Wc 0 ≤ x.sW ^ 2
  hξ : ∀ k ∈ x.K1, b.β * k ≤ 1 ∧ 1 + b.β * k / 2 + (b.β * k) ^ 2 * (5 / 96) ≤ x.ch k ∧
    0 < x.la k ∧ b.ω1 ^ 2 ≤ x.lam2 k ∧ b.ω1 ^ 2 ≤ 2 * x.ch k ^ 2 - 1 ∧
    x.gb * (2 * x.ch k ^ 2 - 1) + (1 - x.gb) * b.ω1 ^ 2 ≤ x.lam2 k ∧ 0 < x.ξ k ∧ 0 ≤ x.n1 k ∧
    xq n H k b.β x.gb b.gam b.ψ1 (x.ch k) (x.la k) (x.lam2 k) (x.n1 k) ≤ x.ξ k ^ 2
  hχ : x.μχ + ∑ k ∈ x.K1, x.ξ k + (x.ω * x.sW + 1) * x.NA ≤ x.χ
  hα1 : x.χ ^ 2 ≤ x.α1 ^ 2 * (1 - x.tau 0)
  hD : 0 ≤ 1 + Dq (x.tau 0) x.μ (x.η + n * x.mc) ∧ 0 ≤ 1 + Dq (x.tau 0) x.μ 0
  hL : 0 < x.Lo ∧ Dq (x.tau 0) x.μ (x.η + n * x.mc) ≤ 1 ∧
    x.Lo ≤ (1 - x.tau 0) * (1 - Dq (x.tau 0) x.μ (x.η + n * x.mc)) ^ (a2 + 2)
  hsr : 0 ≤ x.sr ∧ (a2 + 2) * (a2 + 1) / 2 * (1 + Dq (x.tau 0) x.μ (x.η + n * x.mc)) ^ a2 *
      ((x.α1 + x.α2 + x.α3) / x.α2 * (1 + Dq (x.tau 0) x.μ 0)) *
      (((1 + x.η) ^ 2 * b.m1r + 4 * x.η * b.m1c) * (1 + x.μ + ∑ π, x.tc π)) ≤ x.sr * x.Lo
  hα3 : (n * x.mc * (1 + x.η) * (1 + x.μ + x.tau 0)) ^ 2 ≤ x.α3 ^ 2 * (1 - x.tau 0)
  hs0 : 1 + x.del 0 + (a2 + 2) * (n * (((1 + x.η) * b.m2c + x.mc) * x.zq x.tc) +
        (1 + 2 * x.tau x.ns) * x.del x.ns) +
      (a2 + 2) * (a2 + 1) / 2 *
        (((x.α1 + x.α2 + x.α3) * (x.α1 + x.α3) + (x.α1 + x.α2 + x.α3) / x.α2 * (1 + Dq (x.tau 0) x.μ 0) *
            (n * (((1 + x.η) ^ 2 * b.m2r + 4 * x.η * b.m2c) * x.zq x.tc))) *
            (1 + Dq (x.tau 0) x.μ (x.η + n * x.mc)) ^ a2 +
          ∑ i ∈ range x.ns, x.del i * (1 + x.tau (i + 1)) *
            Dq (x.tau (i + 1)) x.μ (x.η + n * x.mc) ^ 2 *
            (1 + Dq (x.tau (i + 1)) x.μ (x.η + n * x.mc)) ^ a2) ≤ x.s0
  hσ : (1 + x.mc) ^ (a2 + 2) * (1 + x.sr) ≤ x.sig
  heps : (1 + x.η) * ((1 + x.μ + 2 * x.tau x.ns) * x.del x.ns +
        x.tau x.ns * (x.eb ^ ((x.θ x.ns + 1) * (x.θ x.ns + 2) / 2) / x.Wc x.ns ^ x.θ x.ns)) +
      n * ((1 + x.η) * (b.m1t * (1 + x.μ + ∑ π, x.tt π) + b.m2t * x.zq x.tt)) ≤ x.eps

end Mldsa.LawG.VC
