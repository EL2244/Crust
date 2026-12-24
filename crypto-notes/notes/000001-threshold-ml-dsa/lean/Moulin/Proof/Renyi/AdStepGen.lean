import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.AdStepC
import Moulin.Proof.Renyi.AdStepRho

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

lemma Test.mono {j : J} {Φ : (ι → ℝ) → ℝ} {m1 m2 m1' m2' : ℝ} (h : Test Y j Φ m1 m2) (h1 : m1 ≤ m1')
    (h2 : m2 ≤ m2') : Test Y j Φ m1' m2' :=
  ⟨h.tame, h.nonneg, h.dep, h.mean.trans h1, h.m2_nonneg.trans h2,
    h.l2.trans (pow_le_pow_left₀ h.m2_nonneg h2 2)⟩

lemma sqrt_le_of {X m : ℝ} (h : X ≤ m ^ 2) (hm : 0 ≤ m) : √X ≤ m :=
  Real.sqrt_le_iff.2 ⟨hm, h⟩

set_option maxHeartbeats 800000 in
theorem stepOK_gen {ρ bb Smax cap gb cb ρ0 : ℝ} {A : Acts Y V} (c : StepC)
    {κ Aρ τ0 s1 z0 ccap kc k1 kK Γ q q2 r e1 e2 : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hAρ : Aρ * ρ ^ 2 = 1) (hbb : 0 < bb) (hκ0 : 0 ≤ κ)
    (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hκ : κ * bb ≤ Smax) (hcap : ccap * bb ≤ cap)
    (hgb : gb < 1) (hcb : cb < 1) (hρ0 : 0 ≤ ρ0)
    (hΓ : ∀ x : ℝ, 0 < x → x ≤ gb → x * Real.exp (κ * bb) ≤ cb → x * bb / (1 - x) ≤ Γ)
    (hq : ∀ x : ℝ, 0 < x → x ≤ gb → x * Real.exp (κ * bb) ≤ cb →
      x * Real.exp (((N : ℝ) - 1) * bb ^ 2 / 2) ≤ q)
    (hq2 : ∀ x : ℝ, 0 < x → x ≤ gb → x * Real.exp (κ * bb) ≤ cb →
      x * Real.exp (bb ^ 2 * (((N : ℝ) - 1) + N * Aρ) / 2) ≤ q2)
    (hr : ∀ x : ℝ, 0 < x → x ≤ gb → x * Real.exp (κ * bb) ≤ cb → x * Real.exp (k1 * bb) ≤ r)
    (nβ : Aρ * bb ^ 2 ≤ c.β) (nβ1 : c.β < 1)
    (nτ : 0 < τ0) (ns1 : 0 < s1) (n2 : 2 * s1 ≤ τ0) (nsu : Aρ * bb ^ 2 ≤ s1 ^ 2)
    (nτκ : τ0 ^ 2 * Aρ ≤ κ ^ 2) (nγ : gb / (1 - gb) ≤ c.gam)
    (nψ : (gb / (1 - gb)) ^ 2 * EpsiSq τ0 s1 ≤ c.ψ1 ^ 2) (nψ0 : 0 ≤ c.ψ1)
    (nμ : gb / (1 - gb) * Epsi τ0 s1 ≤ c.μ1)
    (nω : (1 + e1) * (1 + Aρ * Γ ^ 2 / (1 - c.β)) + (1 + 1 / e1) * c.ψ1 ^ 2 ≤ c.ω1 ^ 2)
    (nω1 : 1 ≤ c.ω1) (ne1 : 0 < e1)
    (nkc : bb ≤ kc) (nc1 : gb * Epsi τ0 s1 + 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2) ≤ c.m1c)
    (nc2 : (1 + e2) * (gb ^ 2 * EpsiSq τ0 s1) + (1 + 1 / e2) *
      (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)) ^ 2 ≤ c.m2c ^ 2)
    (nc20 : 0 ≤ c.m2c) (ne2 : 0 < e2)
    (nN : 1 ≤ N) (nk1 : 0 < k1) (nk1κ : k1 ≤ κ) (nkK : 0 < kK) (nq1 : q < 1) (nq21 : q2 < 1)
    (nr1 : r < 1)
    (nr : q / (1 - q) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) *
      Real.exp (-(k1 * kK) + kK ^ 2 / 2) ≤ c.m1r)
    (nr2 : q2 / (1 - q2) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) *
      Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2) ≤ c.m2r)
    (nz0 : 0 < z0) (nzc : z0 ^ 2 * Aρ ≤ (ccap - bb / 2) ^ 2) (nzc2 : bb / 2 ≤ ccap)
    (nt1 : 4 * Pt z0 ≤ c.m1t) (nt2 : 8 * Pt z0 ≤ c.m2t ^ 2) (nt20 : 0 ≤ c.m2t) :
    StepOK ρ Smax cap gb ρ0 A c := by
  have hat : ∀ j b, Att A ρ Smax gb cb bb κ Aρ j b := fun j b =>
    ⟨hρ, hρ1, hAρ, hG.g_pos j b, hG.g_le j b, hgb, hG.c_le j b, hcb, hG.v_le j b, hbb, hκ, hκ0⟩
  have hgx : ∀ j b, A.g j b * Real.exp (κ * bb) ≤ cb := fun j b =>
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hκ) (hG.g_pos j b).le) (hG.c_le j b)
  have hS0 : 0 ≤ Smax := le_trans (mul_nonneg hκ0 hbb.le) hκ
  have hpsi : ∀ j b, ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) ≤ Epsi τ0 s1 ∧
      ∫ y, psi1 Smax (A.vt ρ j b) y ^ 2 ∂(γ ι) ≤ EpsiSq τ0 s1 := fun j b => by
    have hu := (hat j b).u_le
    have h1 : sq (A.vt ρ j b) ≤ s1 ^ 2 := hu.trans nsu
    have h2 : τ0 ^ 2 * sq (A.vt ρ j b) ≤ Smax ^ 2 := by
      have a1 : τ0 ^ 2 * sq (A.vt ρ j b) ≤ τ0 ^ 2 * (Aρ * bb ^ 2) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      have a2 : τ0 ^ 2 * (Aρ * bb ^ 2) ≤ (κ * bb) ^ 2 := by
        rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right nτκ (sq_nonneg _)
      have a3 : (κ * bb) ^ 2 ≤ Smax ^ 2 := pow_le_pow_left₀ (mul_nonneg hκ0 hbb.le) hκ 2
      linarith
    exact ⟨psi_mean_le nτ ns1 (by linarith) h1 hS0 h2, psi_sq_le nτ ns1 n2 h1 hS0 h2⟩
  refine ⟨fun j b => (hat j b).u_le.trans nβ, fun j b => ?_, nω1, fun j b => ?_, nψ0, fun j b => ?_,
    fun j b => ?_, fun j b => ?_, fun j b => ?_, fun j b => ?_⟩
  · have hg0 := hG.g_pos j b
    have hg1 := hG.g_le j b
    refine le_trans ?_ nγ
    have a1 : A.g j b / (1 - A.g j b) ≤ gb / (1 - A.g j b) :=
      div_le_div_of_nonneg_right hg1 (by linarith)
    have a2 : gb / (1 - A.g j b) ≤ gb / (1 - gb) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    linarith
  · have h := hat j b
    refine (h.W_l2 ne1).trans (le_trans ?_ nω)
    have w0 := h.W0_le nβ nβ1 (hΓ _ (hG.g_pos j b) (hG.g_le j b) (hgx j b))
    have p := h.P_l2.trans (le_trans (mul_le_mul_of_nonneg_left (hpsi j b).2 (sq_nonneg _)) nψ)
    have := mul_le_mul_of_nonneg_left p (by positivity : (0 : ℝ) ≤ 1 + 1 / e1)
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + (A.g j b / (1 - A.g j b)) ^ 2 *
      (Real.exp (sq (A.vt ρ j b)) - 1) ≤ 1 + Aρ * Γ ^ 2 / (1 - c.β)) (by linarith : (0 : ℝ) ≤ 1 + e1)
    linarith
  · exact (hat j b).P_l2.trans (le_trans (mul_le_mul_of_nonneg_left (hpsi j b).2 (sq_nonneg _)) nψ)
  · refine (hat j b).W_mean.trans ?_
    have hgb' : 0 ≤ gb / (1 - gb) := div_nonneg (le_trans (hG.g_pos j b).le (hG.g_le j b))
      (by linarith)
    have := mul_le_mul_of_nonneg_left (hpsi j b).1 hgb'
    linarith
  · obtain ⟨Φ, hT, hx⟩ := (hat j b).clip_test hρ0 nkc ne2 (hpsi j b).1 (hpsi j b).2
    exact ⟨Φ, Test.mono hT nc1 (sqrt_le_of nc2 nc20), hx⟩
  · have hg0 := hG.g_pos j b
    have hg1 := hG.g_le j b
    obtain ⟨Φ, hT, hx⟩ := (hat j b).rho_test nN nk1 nk1κ nkK (hq _ hg0 hg1 (hgx j b)) nq1
      (hq2 _ hg0 hg1 (hgx j b)) nq21 (hr _ hg0 hg1 (hgx j b)) nr1
    exact ⟨Φ, Test.mono hT nr nr2, hx⟩
  · obtain ⟨Φ, hT, hx⟩ := (hat j b).cap_test hcap nz0 nzc nzc2
    exact ⟨Φ, Test.mono hT nt1 (sqrt_le_of nt2 nt20), hx⟩

noncomputable def cH : StepC :=
  ⟨99 / 25000, 141 / 50, 10045 / 10000, 1 / 2 ^ 35, 1 / 2 ^ 66, 33 / 50 / 2 ^ 69, 1 / 2 ^ 37, 16 / 5, 4,
    1 / 2 ^ 204, 7 / 10 / 2 ^ 101⟩

end Moulin.Proof.Renyi.Ad.StepP
