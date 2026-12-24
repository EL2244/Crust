import Moulin.Proof.Nonce.Spec
import Moulin.Proof.Renyi.AdSpec

open Moulin.Proof.Nonce (K1 n1q)

open Finset

namespace Moulin.Proof.Nonce.C2
open Moulin.Proof.Renyi

namespace Cl

def qv : Fin 4 → ℕ := ![10, 6, 3, 1]
def Nq : Fin 4 → ℚ := ![(1 / 2 ^ 20 : ℚ), (1 / 2 ^ 22 : ℚ), (1 / 2 ^ 42 : ℚ), (1 / 2 ^ 111 : ℚ)]
def NAq : ℚ := (1 / 2 ^ 58 : ℚ)
def gbq : ℚ := (369 / 500 : ℚ)
def cbq : ℚ := (99 / 100 : ℚ)
def r0q : ℚ := (1 / 2 ^ 41 : ℚ)
def bq : ℚ := (99 / 25000 : ℚ)
def gamq : ℚ := (141 / 50 : ℚ)
def om1q : ℚ := (10049 / 10000 : ℚ)
def psi1q : ℚ := (1 / 2 ^ 33 : ℚ)
def mu1q : ℚ := (1 / 2 ^ 66 : ℚ)
def m1cq : ℚ := (3 / 2 ^ 71 : ℚ)
def m2cq : ℚ := (1 / 2 ^ 35 : ℚ)
def m1rq : ℚ := (16 / 5 : ℚ)
def m2rq : ℚ := (2 ^ 2 : ℚ)
def m1tq : ℚ := (1 / 2 ^ 204 : ℚ)
def m2tq : ℚ := (3 / 2 ^ 103 : ℚ)
def eta1 : ℚ := (99 / 2 ^ 41 : ℚ)
def eta : ℚ := (25952257 / 2 ^ 57 : ℚ)
def mu : ℚ := (1 / 2 ^ 60 : ℚ)
def om : ℚ := (17108475 / 2 ^ 24 : ℚ)
def eb : ℚ := (4261271 / 2 ^ 22 : ℚ)
def mc : ℚ := (6294529 / 2 ^ 92 : ℚ)
def sW : ℚ := (2 ^ 1 : ℚ)
def chi : ℚ := (9267987 / 2 ^ 64 : ℚ)
def al1 : ℚ := (18536207 / 2 ^ 65 : ℚ)
def al2 : ℚ := (30011997 / 2 ^ 65 : ℚ)
def al3 : ℚ := (3147383 / 2 ^ 89 : ℚ)
def Lo : ℚ := (1071601126285 / 2 ^ 40 : ℚ)
def sr : ℚ := (11141 / 2 ^ 76 : ℚ)
def tcq : Fin 4 → ℚ := ![(1 / 2 ^ 14 : ℚ), (1 / 2 ^ 14 : ℚ), (1 / 2 ^ 14 : ℚ), (1 / 2 ^ 14 : ℚ)]
def ttq : Fin 4 → ℚ := ![(1 / 2 ^ 5 : ℚ), (1 / 2 ^ 5 : ℚ), (1 / 2 ^ 8 : ℚ), (1 / 2 ^ 8 : ℚ)]
def Tl : List (List ℚ) := [[(24335 / 2 ^ 31 : ℚ), (14763 / 2 ^ 30 : ℚ), (48201 / 2 ^ 44 : ℚ), (34437 / 2 ^ 72 : ℚ)],
  [(66329 / 2 ^ 31 : ℚ), (37279 / 2 ^ 29 : ℚ), (60937 / 2 ^ 40 : ℚ), (37461 / 2 ^ 62 : ℚ)],
  [(43695 / 2 ^ 29 : ℚ), (44569 / 2 ^ 27 : ℚ), (17407 / 2 ^ 34 : ℚ), (32191 / 2 ^ 52 : ℚ)],
  [(59753 / 2 ^ 28 : ℚ), (28297 / 2 ^ 24 : ℚ), (11123 / 2 ^ 29 : ℚ), (17963 / 2 ^ 41 : ℚ)],
  [(9201 / 2 ^ 24 : ℚ), (60705 / 2 ^ 23 : ℚ), (41567 / 2 ^ 27 : ℚ), (19305 / 2 ^ 32 : ℚ)],
  [(34279 / 2 ^ 25 : ℚ), (20725 / 2 ^ 20 : ℚ), (8393 / 2 ^ 22 : ℚ), (46897 / 2 ^ 27 : ℚ)],
  [(46433 / 2 ^ 25 : ℚ), (16919 / 2 ^ 19 : ℚ), (5215 / 2 ^ 20 : ℚ), (49051 / 2 ^ 24 : ℚ)]]
def Wl : List ℕ := [4, 5, 6, 7, 8, 9, 9]
def thl : List ℕ := [87, 101, 113, 122, 131, 138, 138]
def dell : List ℚ := [(32285 / 2 ^ 82 : ℚ), (64637 / 2 ^ 111 : ℚ), (64687 / 2 ^ 138 : ℚ), (64715 / 2 ^ 166 : ℚ), (64761 / 2 ^ 191 : ℚ), (64851 / 2 ^ 208 : ℚ), (32497 / 2 ^ 215 : ℚ)]
def ns : ℕ := 6
def tq (i : ℕ) (π : Fin 4) : ℚ := (Tl.getD (min i ns) []).getD π 1
def Wq (i : ℕ) : ℚ := (Wl.getD (min i ns) 1 : ℚ)
def thq (i : ℕ) : ℕ := thl.getD (min i ns) 0
def delq (i : ℕ) : ℚ := dell.getD (min i ns) 1
def chq (k : ℕ) : ℚ :=
  if k = 4 then (528457 / 2 ^ 19 : ℚ) else
  if k = 6 then (265277 / 2 ^ 18 : ℚ) else
  if k = 8 then (532659 / 2 ^ 19 : ℚ) else
  if k = 10 then (1069545 / 2 ^ 20 : ℚ) else
  if k = 12 then (1073789 / 2 ^ 20 : ℚ) else
  if k = 14 then (539025 / 2 ^ 19 : ℚ) else
  if k = 16 then (1082327 / 2 ^ 20 : ℚ) else
  if k = 18 then (543311 / 2 ^ 19 : ℚ) else
  if k = 20 then (1090933 / 2 ^ 20 : ℚ) else
  if k = 22 then (547631 / 2 ^ 19 : ℚ) else
  if k = 24 then (137451 / 2 ^ 17 : ℚ) else 0
def laq (k : ℕ) : ℚ :=
  if k = 4 then (57 / 1000 : ℚ) else
  if k = 6 then (17 / 250 : ℚ) else
  if k = 8 then (77 / 1000 : ℚ) else
  if k = 10 then (17 / 200 : ℚ) else
  if k = 12 then (91 / 1000 : ℚ) else
  if k = 14 then (97 / 1000 : ℚ) else
  if k = 16 then (51 / 500 : ℚ) else
  if k = 18 then (107 / 1000 : ℚ) else
  if k = 20 then (111 / 1000 : ℚ) else
  if k = 22 then (23 / 200 : ℚ) else
  if k = 24 then (119 / 1000 : ℚ) else 0
def lam2q (k : ℕ) : ℚ :=
  if k = 4 then (1075987 / 2 ^ 20 : ℚ) else
  if k = 6 then (1088491 / 2 ^ 20 : ℚ) else
  if k = 8 then (275273 / 2 ^ 18 : ℚ) else
  if k = 10 then (1113795 / 2 ^ 20 : ℚ) else
  if k = 12 then (1126599 / 2 ^ 20 : ℚ) else
  if k = 14 then (1139505 / 2 ^ 20 : ℚ) else
  if k = 16 then (2251 / 2 ^ 11 : ℚ) else
  if k = 18 then (1165625 / 2 ^ 20 : ℚ) else
  if k = 20 then (1178839 / 2 ^ 20 : ℚ) else
  if k = 22 then (1192161 / 2 ^ 20 : ℚ) else
  if k = 24 then (301397 / 2 ^ 18 : ℚ) else 0
def xiq (k : ℕ) : ℚ :=
  if k = 4 then (909075 / 2 ^ 61 : ℚ) else
  if k = 6 then (1190871 / 2 ^ 64 : ℚ) else
  if k = 8 then (1956715 / 2 ^ 69 : ℚ) else
  if k = 10 then (778673 / 2 ^ 65 : ℚ) else
  if k = 12 then (2057513 / 2 ^ 67 : ℚ) else
  if k = 14 then (1375073 / 2 ^ 68 : ℚ) else
  if k = 16 then (327479 / 2 ^ 69 : ℚ) else
  if k = 18 then (808575 / 2 ^ 75 : ℚ) else
  if k = 20 then (453329 / 2 ^ 77 : ℚ) else
  if k = 22 then (195361 / 2 ^ 79 : ℚ) else
  if k = 24 then (119465 / 2 ^ 83 : ℚ) else 0
def s0q : ℚ := (604462909807314587410781 / 2 ^ 79 : ℚ)
def sigq : ℚ := (151115727451828646958907 / 2 ^ 77 : ℚ)
def epsq : ℚ := (44477 / 2 ^ 215 : ℚ)

end Cl

open Moulin.Proof.Nonce.C2.Cl in
structure StepB (c : Ad.StepC) : Prop where
  β0 : 0 ≤ c.β
  β1 : c.β ≤ (bq : ℝ)
  gam0 : 0 ≤ c.gam
  gam1 : c.gam ≤ (gamq : ℝ)
  ω0 : 1 ≤ c.ω1
  ω1 : c.ω1 ≤ (om1q : ℝ)
  ψ0 : 0 ≤ c.ψ1
  ψ1 : c.ψ1 ≤ (psi1q : ℝ)
  μ0 : 0 ≤ c.μ1
  μ1 : c.μ1 ≤ (mu1q : ℝ)
  m1c0 : 0 ≤ c.m1c
  m1c1 : c.m1c ≤ (m1cq : ℝ)
  m2c0 : 0 ≤ c.m2c
  m2c1 : c.m2c ≤ (m2cq : ℝ)
  m1r0 : 0 ≤ c.m1r
  m1r1 : c.m1r ≤ (m1rq : ℝ)
  m2r0 : 0 ≤ c.m2r
  m2r1 : c.m2r ≤ (m2rq : ℝ)
  m1t0 : 0 ≤ c.m1t
  m1t1 : c.m1t ≤ (m1tq : ℝ)
  m2t0 : 0 ≤ c.m2t
  m2t1 : c.m2t ≤ (m2tq : ℝ)

namespace Cl

def Dq (τ m e : ℚ) : ℚ := (1 + (2 * τ + m) / (1 - τ)) * (1 + e) - 1
def tau (i : ℕ) : ℚ := ∑ π, tq i π
def zq' (t : Fin 4 → ℚ) : ℚ := ∑ π, (om * Nq π) ^ qv π * ((1 + eb) / 2) / t π ^ (qv π - 1)
def xiq2 (k : ℕ) : ℚ :=
  (1 + laq k) ^ 4 * lam2q k ^ 4 * 4 *
    (bq * chq k ^ 2 * (gbq + (1 + 1 / laq k) * (17 / 16) * gamq * (bq * k) / 4) * (k / 11264) +
      (1 + 1 / laq k) * 17 * psi1q ^ 2) * n1q k ^ 2

lemma c_eta : r0q ≤ eta1 ∧ r0q * cbq ≤ eta1 * (1 - cbq) ∧ (1 + eta1) ^ 4 ≤ 1 + eta ∧
    eta + 4 * mc ≤ 1 / 2 := by decide +kernel
lemma c_mu : (1 + mu1q) ^ 4 ≤ 1 + mu ∧ 0 < mu := by decide +kernel
lemma c_om : om1q ^ 4 ≤ om ∧ 1 ≤ om1q := by decide +kernel
lemma c_eb : 1 + 4 * bq + (4 * bq) ^ 2 / 2 + (4 * bq) ^ 3 / 6 + (4 * bq) ^ 4 * (5 / 96) ≤ eb ∧
    4 * bq ≤ 1 := by decide +kernel
lemma c_mc : m1cq * (1 + eta) * (1 + ∑ π, tcq π) ≤ mc * (1 - eta) * (1 - ∑ π, tcq π) ∧
    ∑ π, tcq π < 1 ∧ (∀ π, 0 < tcq π) ∧ (∀ π, 0 < ttq π) := by decide +kernel
lemma c_t : (∀ i ≤ ns, ∀ π, 0 < tq i π) ∧ (∀ i < ns, ∀ π, tq i π ≤ tq (i + 1) π) ∧
    (∀ i < ns, Wq i ≤ Wq (i + 1)) ∧ 1 ≤ Wq 0 ∧ tau ns < 1 / 2 := by decide +kernel
lemma c_del : ∀ i ≤ ns, eb ^ (thq i * (thq i + 1) / 2) / Wq i ^ thq i +
    ∑ π, (Wq i * om ^ (2 * qv π) + 1) * (Nq π / tq i π) ^ (2 * qv π) ≤ delq i := by decide +kernel
lemma c_sW : Wq 0 ≤ sW ^ 2 ∧ 0 < sW := by decide +kernel
lemma c_xi : ∀ k ∈ K1, 1 + bq * k / 2 + (bq * k) ^ 2 * (5 / 96) ≤ chq k ∧ bq * k ≤ 1 ∧ 0 < laq k ∧ om1q ^ 2 ≤ lam2q k ∧
    om1q ^ 2 ≤ 2 * chq k ^ 2 - 1 ∧ gbq * (2 * chq k ^ 2 - 1) + (1 - gbq) * om1q ^ 2 ≤ lam2q k ∧
    0 < xiq k ∧ xiq2 k ≤ xiq k ^ 2 := by decide +kernel
lemma c_chi : mu + ∑ k ∈ K1, xiq k + (om * sW + 1) * NAq ≤ chi := by decide +kernel
lemma c_al : chi ^ 2 ≤ al1 ^ 2 * (1 - tau 0) ∧
    (4 * mc * (1 + eta) * (1 + mu + tau 0)) ^ 2 ≤ al3 ^ 2 * (1 - tau 0) ∧
    0 < al1 ∧ 0 < al2 ∧ 0 < al3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma c_L : 0 < Lo ∧ Dq (tau 0) mu (eta + 4 * mc) ≤ 1 ∧
    Lo ≤ (1 - tau 0) * (1 - Dq (tau 0) mu (eta + 4 * mc)) ^ (510 + 2) := by decide +kernel
set_option maxRecDepth 100000 in
lemma c_sr : 0 ≤ sr ∧ (510 + 2) * (510 + 1) / 2 * (1 + Dq (tau 0) mu (eta + 4 * mc)) ^ 510 *
      ((al1 + al2 + al3) / al2 * (1 + Dq (tau 0) mu 0)) *
      (((1 + eta) ^ 2 * r0q ^ 2 * m1rq + 4 * eta * m1cq) * (1 + mu + ∑ π, tcq π)) ≤ sr * Lo := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma c_s0 : 1 + delq 0 + (510 + 2) * (4 * (((1 + eta) * m2cq + mc) * zq' tcq) + (1 + 2 * tau ns) * delq ns) +
      (510 + 2) * (510 + 1) / 2 *
        (((al1 + al2 + al3) * (al1 + al3) + (al1 + al2 + al3) / al2 * (1 + Dq (tau 0) mu 0) *
            (4 * (((1 + eta) ^ 2 * r0q ^ 2 * m2rq + 4 * eta * m2cq) * zq' tcq))) *
            (1 + Dq (tau 0) mu (eta + 4 * mc)) ^ 510 +
          ∑ i ∈ range ns, delq i * (1 + tau (i + 1)) * Dq (tau (i + 1)) mu (eta + 4 * mc) ^ 2 *
            (1 + Dq (tau (i + 1)) mu (eta + 4 * mc)) ^ 510) ≤ s0q := by decide +kernel
set_option maxRecDepth 100000 in
lemma c_sig : (1 + mc) ^ (510 + 2) * (1 + sr) ≤ sigq := by decide +kernel
lemma c_eps : (1 + eta) * ((1 + mu + 2 * tau ns) * delq ns +
        tau ns * (eb ^ ((thq ns + 1) * (thq ns + 2) / 2) / Wq ns ^ thq ns)) +
      4 * ((1 + eta) * (m1tq * (1 + mu + ∑ π, ttq π) + m2tq * zq' ttq)) ≤ epsq := by decide +kernel

end Cl
end Moulin.Proof.Nonce.C2
