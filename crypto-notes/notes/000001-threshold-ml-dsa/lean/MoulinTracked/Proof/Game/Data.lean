import Moulin.Proof.Renyi.AdSpec

open Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

def dy (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / 2 ^ p.2

structure Data (m : ℕ) where
  a2 : ℕ
  ns : ℕ
  tab : List (List (ℕ × ℕ × ℕ))
  tL : List (List (ℕ × ℕ))
  qL : List (List ℕ)
  bL : List (List (ℕ × ℕ))
  wL : List ℕ
  thL : List ℕ
  (ellL delL tcL : List (ℕ × ℕ))
  qcL : List ℕ
  ttL : List (ℕ × ℕ)
  qtL : List ℕ
  (chL laL l2L twL nbL w2L xiL : List (ℕ × ℕ))
  (eta1 eta mu om eb mc sW al3 Lo sr ka lam NA xs s0m sigm eps : ℚ)

structure Consts where
  (n H : ℕ)
  nkL : List (ℕ × ℕ)
  (gb cb r0 vb2 beta gam om1 psi1 mu1 m1c m2c m1r m2r m1t m2t : ℚ)

def Consts.nk (K : Consts) (k : ℕ) : ℚ := dy (K.nkL.getD ((k - 4) / 2) (0, 0))
noncomputable def Consts.step (K : Consts) : StepC :=
  ⟨K.beta, K.gam, K.om1, K.psi1, K.mu1, K.m1c, K.m2c, K.m1r, K.m2r, K.m1t, K.m2t⟩

def K1 : Finset ℕ := {4, 6, 8, 10, 12}
def T2 : Finset ℕ := (range 25).image fun i => 2 * i + 4

def tay4 (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96)

def Dq (τ u e : ℚ) : ℚ := (1 + (2 * τ + u) / (1 - τ)) * (1 + e) - 1

namespace Data
variable {m : ℕ} (D : Data m) (K : Consts)

def N (π : Fin m) (q : ℕ) : ℚ := (((D.tab.getD π []).find? fun e => e.1 == q).map fun e => dy e.2).getD 0
def t (i : ℕ) (π : Fin m) : ℚ := dy ((D.tL.getD (min i D.ns) []).getD π (1, 0))
def q (i : ℕ) (π : Fin m) : ℕ := (D.qL.getD (min i D.ns) []).getD π 1
def b (i : ℕ) (π : Fin m) : ℚ := dy ((D.bL.getD (min i D.ns) []).getD π (1, 0))
def W (i : ℕ) : ℚ := (D.wL.getD (min i D.ns) 1 : ℕ)
def th (i : ℕ) : ℕ := D.thL.getD (min i D.ns) 0
def ell (i : ℕ) : ℚ := dy (D.ellL.getD (min i D.ns) (1, 0))
def del (i : ℕ) : ℚ := dy (D.delL.getD (min i D.ns) (1, 0))
def tc (π : Fin m) : ℚ := dy (D.tcL.getD π (1, 0))
def qc (π : Fin m) : ℕ := D.qcL.getD π 1
def tt (π : Fin m) : ℚ := dy (D.ttL.getD π (1, 0))
def qt (π : Fin m) : ℕ := D.qtL.getD π 1
def tau (i : ℕ) : ℚ := ∑ π, D.t i π
def z (q : Fin m → ℕ) (t : Fin m → ℚ) : ℚ := ∑ π, (D.om * D.N π (q π)) ^ q π * ((1 + D.eb) / 2) / t π ^ (q π - 1)
def Dv (i : ℕ) : ℚ := Dq (D.tau i) D.mu (D.eta + K.n * D.mc)
def Qa : ℚ := (1 + D.ka) * ((1 + D.lam) * ((D.mu + D.xs + (D.om * D.sW + 1) * D.NA) ^ 2 / (1 - D.tau 0)) +
  (1 + 1 / D.lam) * D.al3 ^ 2)
def ch (k : ℕ) : ℚ := dy (D.chL.getD ((k - 4) / 2) (1, 0))
def la (k : ℕ) : ℚ := dy (D.laL.getD ((k - 4) / 2) (1, 0))
def l2 (k : ℕ) : ℚ := dy (D.l2L.getD ((k - 4) / 2) (1, 0))
def tw (k : ℕ) : ℚ := dy (D.twL.getD ((k - 4) / 2) (2, 0))
def nb (k : ℕ) : ℚ := dy (D.nbL.getD ((k - 4) / 2) (1, 0))
def w2 (k : ℕ) : ℚ := dy (D.w2L.getD ((k - 4) / 2) (1, 0))
def xi (k : ℕ) : ℚ := dy (D.xiL.getD ((k - 4) / 2) (1, 0))
def cg (k : ℕ) : ℚ := K.gb + (1 + 1 / D.la k) * (17 / 16) * K.gam * (K.beta * k) / 4
def X1 (k : ℕ) : ℚ := (1 + D.la k) ^ K.n * D.l2 k ^ K.n * K.n *
  (K.beta * D.ch k ^ 2 * D.cg K k * (k / K.H) * D.tw k ^ (k - 1) + (1 + 1 / D.la k) * 17 * K.psi1 ^ 2 * D.tw k ^ k) *
  K.nk k ^ 2
def X2 (k : ℕ) : ℚ := (1 + D.la k) ^ K.n * D.l2 k ^ K.n *
  (K.vb2 * D.ch k ^ 2 * D.cg K k * k * D.tw k ^ (k - 1) + K.n * ((1 + 1 / D.la k) * 17 * K.psi1 ^ 2) * 1 * D.tw k ^ k)

def s0L : ℚ := D.del 0 + (D.a2 + 2) * (K.n * (((1 + D.eta) * K.m2c + D.mc) * D.z D.qc D.tc) + (1 + 2 * D.tau D.ns) * D.del D.ns) +
  (D.a2 + 2) * (D.a2 + 1) / 2 * ((D.Qa + (1 + D.ka) / D.ka * (1 + Dq (D.tau 0) D.mu 0) *
      (K.n * (((1 + D.eta) ^ 2 * K.r0 ^ 2 * K.m2r + 4 * D.eta * K.m2c) * D.z D.qc D.tc))) * (1 + D.Dv K 0) ^ D.a2 +
    ∑ i ∈ range D.ns, D.del i * (1 + D.tau (i + 1)) * D.Dv K (i + 1) ^ 2 * (1 + D.Dv K (i + 1)) ^ D.a2)

def epsL : ℚ := (1 + D.eta) * ((1 + D.mu + 2 * D.tau D.ns) * D.del D.ns +
    D.tau D.ns * (D.eb ^ ((D.th D.ns + 1) * (D.th D.ns + 2) / 2) / D.W D.ns ^ D.th D.ns)) +
  K.n * ((1 + D.eta) * (K.m1t * (1 + D.mu + ∑ π, D.tt π) + K.m2t * D.z D.qt D.tt))

def Term (i : ℕ) : Prop :=
  (∀ π, (D.W i * D.om ^ (2 * D.q i π) + 1) * (D.N π (D.q i π) / D.t i π) ^ (2 * D.q i π) ≤ D.b i π) ∧
    D.eb ^ (D.th i * (D.th i + 1) / 2) / D.W i ^ D.th i ≤ D.ell i ∧ D.ell i + ∑ π, D.b i π ≤ D.del i
instance (i : ℕ) : Decidable (D.Term i) := by unfold Term; infer_instance

structure OK : Prop where
  consts : 0 ≤ K.gb ∧ K.gb < 1 ∧ K.cb < 1 ∧ 0 ≤ K.r0 ∧ K.cb * (1 + K.r0) ≤ 1 ∧ 0 ≤ K.vb2 ∧ 0 < K.psi1 ∧ 0 ≤ K.beta ∧
    K.n * K.beta ≤ 1 ∧ 0 ≤ K.gam ∧ 0 ≤ K.mu1 ∧ 0 ≤ K.m1c ∧ 0 ≤ K.m2c ∧ 0 ≤ K.m1r ∧ 0 ≤ K.m2r ∧ 0 ≤ K.m1t ∧ 0 ≤ K.m2t
  signs : 0 ≤ D.mc ∧ 0 < D.NA ∧ 0 < D.xs ∧ 0 < D.sW ∧ 0 < D.mu ∧ 0 < D.al3 ∧ 0 < D.ka ∧ 0 < D.lam ∧ 0 ≤ D.eta ∧
    0 ≤ D.om ∧ 0 ≤ D.s0m ∧ 0 ≤ D.sigm ∧ 0 ≤ D.eps
  eta : K.r0 ≤ D.eta1 ∧ K.r0 * K.cb ≤ D.eta1 * (1 - K.cb) ∧ (1 + D.eta1) ^ K.n ≤ 1 + D.eta ∧ D.eta + K.n * D.mc ≤ 1 / 2
  blk : (1 + K.mu1) ^ K.n ≤ 1 + D.mu ∧ K.om1 ^ K.n ≤ D.om ∧ tay4 (K.n * K.beta) ≤ D.eb
  mc : K.m1c * (1 + D.eta) * (1 + ∑ π, D.tc π) ≤ D.mc * (1 - D.eta) * (1 - ∑ π, D.tc π) ∧ ∑ π, D.tc π < 1
  clip : ∀ π, 0 < D.tc π ∧ 0 < D.tt π ∧ 1 ≤ D.qc π ∧ 1 ≤ D.qt π ∧ 0 < D.N π (D.qc π) ∧ 0 < D.N π (D.qt π)
  pos : ∀ i ≤ D.ns, ∀ π, 0 < D.t i π ∧ 1 ≤ D.q i π ∧ 0 < D.N π (D.q i π)
  mono : (∀ i < D.ns, (∀ π, D.t i π ≤ D.t (i + 1) π) ∧ D.W i ≤ D.W (i + 1)) ∧ 1 ≤ D.W 0 ∧ D.tau D.ns < 1 / 2 ∧
    D.W 0 ≤ D.sW ^ 2
  term : ∀ i ≤ D.ns, D.Term i
  dv : ∀ i ≤ D.ns, 0 ≤ 1 + D.Dv K i
  a3 : (K.n * D.mc * (1 + D.eta) * (1 + D.mu + D.tau 0)) ^ 2 ≤ D.al3 ^ 2 * (1 - D.tau 0)
  lo : 0 < D.Lo ∧ D.Dv K 0 ≤ 1 ∧ D.Lo ≤ (1 - D.tau 0) * (1 - D.Dv K 0) ^ (D.a2 + 2)
  sr : 0 ≤ D.sr ∧ (D.a2 + 2) * (D.a2 + 1) / 2 * (1 + D.Dv K 0) ^ D.a2 * ((1 + D.ka) / D.ka * (1 + Dq (D.tau 0) D.mu 0)) *
    (((1 + D.eta) ^ 2 * K.r0 ^ 2 * K.m1r + 4 * D.eta * K.m1c) * (1 + D.mu + ∑ π, D.tc π)) ≤ D.sr * D.Lo
  s0 : D.s0L K ≤ D.s0m
  sig : (1 + D.mc) ^ (D.a2 + 2) * (1 + D.sr) ≤ 1 + D.sigm
  eps : D.epsL K ≤ D.eps
  grow : ∀ k ∈ T2, K.beta * k ≤ 1 ∧ 1 + K.beta * k / 2 + (K.beta * k) ^ 2 * (5 / 96) ≤ D.ch k ∧ 1 < D.tw k ∧
    K.beta / (D.tw k - 1) ≤ 1 ∧ 0 < D.la k ∧ K.om1 ^ 2 ≤ D.l2 k ∧
    K.gb * tay4 (K.beta / (D.tw k - 1)) + (1 - K.gb) * K.om1 ^ 2 ≤ D.l2 k
  first : ∀ k ∈ K1, 0 < D.xi k ∧ D.X1 K k ≤ D.xi k ^ 2
  second : ∀ k ∈ T2, 0 < D.nb k ∧ 0 ≤ D.w2 k ∧ D.nb k * D.X2 K k ≤ D.w2 k ^ 2
  xs : ∑ k ∈ K1, D.xi k + ∑ k ∈ T2, D.w2 k ≤ D.xs

end Data

end MoulinTracked.Proof.Closing
