import MoulinTracked.Proof.Game.Block
import MoulinTracked.Proof.Game.Defs
import MoulinTracked.Proof.Signs.PClose
import MoulinTracked.Proof.Signs.PThm
import Moulin.Proof.Outcomes.Asm
import Moulin.Proof.Outcomes.Cap
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace MoulinTracked.Proof.Closing
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Renyi.Ad.XL Moulin.Proof.Outcomes
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] [Nonempty D] {Y : Layout ι J}
variable {Ξ : Type} [Fintype Ξ] {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

theorem blockPotG (S : Src Ξ ι) {ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ}
    {A : ActsD Y V D} {c : StepC} {P : Type} [Fintype P] {np : NormP P} {n a2 : ℕ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hρ0 : 0 ≤ ρ0) (hn : Fintype.card J ≤ n) (hcb : cb * (1 + ρ0) ≤ 1)
    (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hS : StepOK ρ Smax cap gb ρ0 A.one c)
    (G : P → (ι → ℝ) → ℝ) (hGt : ∀ π, Tame (G π)) (hF : ∀ y, S.F ρ y = 1 + ∑ π, G π y)
    (hGN : ∀ i π, ∫ y, G π y ^ (2 * np.q i π) ∂(γ ι) ≤ np.N i π ^ (2 * np.q i π))
    (hGc : ∀ π, ∫ y, G π y ^ (2 * np.qc π) ∂(γ ι) ≤ np.Nc π ^ (2 * np.qc π))
    (hGtt : ∀ π, ∫ y, G π y ^ (2 * np.qt π) ∂(γ ι) ≤ np.Nt π ^ (2 * np.qt π))
    (T : Finset ℕ) (Hg : ℕ → (ι → ℝ) → ℝ) (hHt : ∀ k ∈ T, Tame (Hg k)) (ξ : ℕ → ℝ)
    (hξ0 : ∀ k ∈ T, 0 < ξ k)
    (hH : ∀ k ∈ T, Pot (A.lab ρ Smax cap)
      (fun s => (PP ρ Smax gb (A.lab ρ Smax cap) (Hg k) s - QQ Y (Hg k) s) ^ 2) (ξ k ^ 2))
    (hxs : ∑ k ∈ T, ξ k ≤ np.xs)
    (hNA : ∫ y, (S.F ρ y - 1 - ∑ k ∈ T, Hg k y) ^ 2 ∂(γ ι) ≤ np.NA ^ 2)
    (hC : Close2G n a2 gb cb ρ0 c np s0 σ eps) : BlockPotD S ρ Smax cap A (a2 + 2) s0 σ eps := by
  classical
  have hGL := gate_lab hG hρ0 hcb
  have hSL := stepOK_lab (ρ := ρ) (Smax := Smax) (cap := cap) hS
  obtain ⟨Cs, Ψ, e1, hCm, hΨ0, hRΨ, hΨs, hΨi, ⟨Λp, hΛps, hΛp0, hΛpd, hΛpi⟩, he1⟩ :=
    blockR Y S h0 h1 hρ0 hn hGL hSL G hGt hF hGN hGc T Hg hHt ξ hξ0 hH hxs hNA hC
  obtain ⟨sβ, -, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, -, -, -, -, -, -⟩ := hC.signs
  obtain ⟨e1', e2', e3', e4'⟩ := hC.hη1
  have hn' : (Fintype.card J : ℝ) ≤ n := by exact_mod_cast hn
  have hη1 : 0 ≤ hC.η1 := hρ0.trans e1'
  have hnm : 0 ≤ n * hC.mc := by positivity
  have hμ' : (1 + c.μ1) ^ Fintype.card J ≤ 1 + hC.μ := (pow_le_pow_right₀ (by linarith) hn).trans hC.hμ
  have hω : c.ω1 ^ Fintype.card J ≤ hC.ω := (pow_le_pow_right₀ hSL.one_le hn).trans hC.hω
  have heb : Real.exp (Fintype.card J * c.β) ≤ hC.eb :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn' sβ)).trans hC.heb
  have Cx : XL.Ctx S ρ bb Smax cap gb cb ρ0 hC.η1 hC.η hC.μ hC.ω hC.eb hC.mc (A.lab ρ Smax cap) c P
      (ncOf np.qt np.Nt) G hC.tc hC.tt :=
    ⟨specLik, specIdealA, specPot, specTame Ξ ι J (V × D), specPrim ι J (V × D), specPair ι J (V × D),
      h0, h1, hC.gb_lt, hC.cb_lt, hρ0, hGL, hSL, hGt, hF, hC.qt_pos, hC.Nt_pos, hGtt, e1', e2',
      (pow_le_pow_right₀ (by linarith) hn).trans e3', by linarith, sμ1, hμ', hω, sβ, heb, s1c, s2c, s1r,
      s2r, s1t, s2t, hC.tc_pos, hC.tt_pos, hC.tc_lt, smc, hC.hmc⟩
  obtain ⟨hRgm, -, hRg, Λc, hΛc, hΛc0, hΛcd, hΛci⟩ :=
    specCapD Y S ρ bb Smax cap gb cb ρ0 hC.η1 hC.η hC.μ hC.ω hC.eb hC.mc A c P (ncOf np.qt np.Nt) G hC.tc hC.tt
      hG hcb Cx
  have hQ : ∀ s, 0 < Rp S ρ (A.lab ρ Smax cap).sim s := Cx.ideal.2.2.1
  have hRp_ge : ∀ s, 0 ≤ RpL S ρ Smax cap A s := fun s => (hRg s).1.trans (hRg s).2.2
  have hterm : 0 ≤ (1 + hC.η) * (c.m1t * (1 + hC.μ + ∑ π, hC.tt π) +
      c.m2t * zOf (ncOf np.qt np.Nt) hC.ω hC.eb hC.tt) := by
    have := Cx.η_nn
    have := Cx.μ_nn
    have hT : 0 ≤ ∑ π, hC.tt π := sum_nonneg fun π _ => (hC.tt_pos π).le
    have hz : 0 ≤ zOf (ncOf np.qt np.Nt) hC.ω hC.eb hC.tt := sum_nonneg fun π _ => by
      have := hC.tt_pos π; have := hC.Nt_pos π; have := Cx.ω_ge
      have : 0 ≤ hC.eb := (Real.exp_pos _).le.trans heb
      simp only [ncOf]
      positivity
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg s1t (by linarith)) (mul_nonneg s2t hz))
  refine ⟨fun s => if Cs s then RgL S ρ Smax cap A s else 0, Ψ, fun s => Λc s + Λp s,
    fun dd => Measurable.ite (hCm dd) (hRgm dd) measurable_const, fun s => ?_, fun s => ?_,
    fun s => ?_, hΨs, hΨi, supGD_add hΛc (supGD_of hG.g_nonneg hG.g_pos hΛps),
    fun s => add_nonneg (hΛc0 s) (hΛp0 s), fun s => ?_, ?_⟩
  · dsimp only; split
    · exact (hRg s).1
    · exact le_rfl
  · dsimp only; split
    · exact (hRg s).2.2
    · exact hRp_ge s
  · dsimp only; split
    · next h =>
      refine le_trans ?_ (hRΨ s h)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hRg s).1 (hRg s).2.1 _) (pow_nonneg (hQ s).le _)
    · rw [zero_pow (by omega), zero_div]
      exact hΨ0 s
  · dsimp only; split
    · next h => have := hΛcd s; have := hΛp0 s; linarith
    · next h =>
      have h1 := hΛcd s
      have h2 := hΛpd s
      simp only [if_neg h] at h2
      have h3 := (hRg s).2.1
      linarith
  · have := mul_le_mul_of_nonneg_right hn' hterm
    linarith

set_option maxHeartbeats 800000 in
theorem blockAvg_of (W : PSrc 𝔄 Ξ ι) {ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ} {A : ActsD Y V D}
    {c : StepC} {P : Type} [Fintype P] {n a2 : ℕ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hρ0 : 0 ≤ ρ0) (hn : Fintype.card J ≤ n)
    (hcb : cb * (1 + ρ0) ≤ 1)
    (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hS : StepOK ρ Smax cap gb ρ0 A.one c)
    (C : CloseP P n a2 gb cb ρ0 c s0 σ eps)
    (G : 𝔄 → P → (ι → ℝ) → ℝ) (hGt : ∀ x π, Tame (G x π))
    (hF : ∀ x y, (W.S x).F ρ y = 1 + ∑ π, G x π y)
    (Nx : 𝔄 → ℕ → P → ℝ) (Ncx Ntx : 𝔄 → P → ℝ) (hNx : ∀ x i π, 0 < Nx x i π)
    (hNcx : ∀ x π, 0 < Ncx x π) (hNtx : ∀ x π, 0 < Ntx x π)
    (hGN : ∀ x i π, ∫ y, G x π y ^ (2 * C.q i π) ∂(γ ι) ≤ Nx x i π ^ (2 * C.q i π))
    (hGc : ∀ x π, ∫ y, G x π y ^ (2 * C.qc π) ∂(γ ι) ≤ Ncx x π ^ (2 * C.qc π))
    (hGtt : ∀ x π, ∫ y, G x π y ^ (2 * C.qt π) ∂(γ ι) ≤ Ntx x π ^ (2 * C.qt π))
    (T : Finset ℕ) (Hg : 𝔄 → ℕ → (ι → ℝ) → ℝ) (hHt : ∀ x, ∀ k ∈ T, Tame (Hg x k))
    (ξ : 𝔄 → ℕ → ℝ) (hξ0 : ∀ x, ∀ k ∈ T, 0 < ξ x k)
    (hH : ∀ x, ∀ k ∈ T,
      Pot (A.lab ρ Smax cap)
        (fun s => (PP ρ Smax gb (A.lab ρ Smax cap) (Hg x k) s - QQ Y (Hg x k) s) ^ 2) (ξ x k ^ 2))
    (NAx : 𝔄 → ℝ) (hNAx : ∀ x, 0 < NAx x)
    (hNA : ∀ x, ∫ y, ((W.S x).F ρ y - 1 - ∑ k ∈ T, Hg x k y) ^ 2 ∂(γ ι) ≤ NAx x ^ 2)
    (w : ℕ → ℝ) (hw : ∀ k ∈ T, 0 < w k) (hEξ : ∀ k ∈ T, ∑ x, W.u x * ξ x k ^ 2 ≤ w k ^ 2)
    (hxs : ∑ k ∈ T, w k ≤ C.xs)
    (hEN : ∀ i π, ∑ x, W.u x * Nx x i π ^ (2 * C.q i π) ≤ C.N i π ^ (2 * C.q i π))
    (hENc : ∀ π, ∑ x, W.u x * Ncx x π ^ (2 * C.qc π) ≤ C.Nc π ^ (2 * C.qc π))
    (hENt : ∀ π, ∑ x, W.u x * Ntx x π ^ (2 * C.qt π) ≤ C.Nt π ^ (2 * C.qt π))
    (hENA : ∑ x, W.u x * NAx x ^ 2 ≤ C.NA ^ 2) :
    BlockAvg W ρ Smax cap A (a2 + 2) s0 σ eps := by
  classical
  let xsx : 𝔄 → ℝ := fun x => √((∑ k ∈ T, w k) * ∑ k ∈ T, ξ x k ^ 2 / w k)
  have hxs1 : ∀ x, ∑ k ∈ T, ξ x k ≤ xsx x := fun x => sum_le_cs T (ξ x) w hw
  have hSw : 0 ≤ ∑ k ∈ T, w k := sum_nonneg fun k hk => (hw k hk).le
  have hExs : ∑ x, W.u x * xsx x ^ 2 ≤ C.xs ^ 2 := by
    have e : ∀ x, xsx x ^ 2 = (∑ k ∈ T, w k) * ∑ k ∈ T, ξ x k ^ 2 / w k := fun x =>
      Real.sq_sqrt (mul_nonneg hSw (sum_nonneg fun k hk => div_nonneg (sq_nonneg _) (hw k hk).le))
    simp only [e]
    have e2 : ∑ x, W.u x * ((∑ k ∈ T, w k) * ∑ k ∈ T, ξ x k ^ 2 / w k) =
        (∑ k ∈ T, w k) * ∑ k ∈ T, (∑ x, W.u x * ξ x k ^ 2) / w k := by
      rw [mul_sum]
      simp only [mul_sum, sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring
    rw [e2]
    have e3 : ∑ k ∈ T, (∑ x, W.u x * ξ x k ^ 2) / w k ≤ ∑ k ∈ T, w k :=
      sum_le_sum fun k hk => by
        rw [div_le_iff₀ (hw k hk)]
        nlinarith [hEξ k hk]
    have := C.signs.2.2.2.2.2.2.2.2.2.2.2.1
    calc (∑ k ∈ T, w k) * ∑ k ∈ T, (∑ x, W.u x * ξ x k ^ 2) / w k
        ≤ (∑ k ∈ T, w k) * ∑ k ∈ T, w k := mul_le_mul_of_nonneg_left e3 hSw
      _ ≤ C.xs ^ 2 := by nlinarith
  obtain ⟨s0', eps', hC, hs1, he0, hES, hEE⟩ := closeP_avg C W.u W.u_nonneg W.sum_u Nx Ncx Ntx NAx xsx
    hNx hNcx hNtx hNAx (fun x => Real.sqrt_nonneg _) hEN hENc hENt hENA hExs
  refine ⟨s0', eps', hs1, he0, fun x => ?_, hES, hEE⟩
  obtain ⟨Cx⟩ := hC x
  exact blockPotG (W.S x) h0 h1 hρ0 hn hcb hG hS (G x) (hGt x) (hF x) (hGN x) (hGc x) (hGtt x)
    T (Hg x) (hHt x) (ξ x) (hξ0 x) (hH x) (hxs1 x) (hNA x) Cx

end MoulinTracked.Proof.Closing
