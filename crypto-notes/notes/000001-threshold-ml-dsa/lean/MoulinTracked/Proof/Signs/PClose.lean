import MoulinTracked.Proof.Signs.PCloseC
import Moulin.Proof.Renyi.OneLem
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {P : Type} [Fintype P] {𝔄 : Type} [Fintype 𝔄]

def npOf {n a2 : ℕ} {gb cb ρ0 s0 σ eps : ℝ} {c : StepC} (C : CloseP P n a2 gb cb ρ0 c s0 σ eps)
    (N : ℕ → P → ℝ) (Nc Nt : P → ℝ) (NA xs : ℝ) : NormP P :=
  ⟨C.q, N, C.qc, Nc, C.qt, Nt, NA, xs⟩

set_option maxHeartbeats 800000 in
theorem closeP_avg {n a2 : ℕ} {gb cb ρ0 s0 σ eps : ℝ} {c : StepC}
    (C : CloseP P n a2 gb cb ρ0 c s0 σ eps) (u : 𝔄 → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu : ∑ x, u x = 1)
    (Nx : 𝔄 → ℕ → P → ℝ) (Ncx Ntx : 𝔄 → P → ℝ) (NAx xsx : 𝔄 → ℝ)
    (hNx : ∀ x i π, 0 < Nx x i π) (hNcx : ∀ x π, 0 < Ncx x π) (hNtx : ∀ x π, 0 < Ntx x π)
    (hNAx : ∀ x, 0 < NAx x) (hxsx : ∀ x, 0 ≤ xsx x)
    (hEN : ∀ i π, ∑ x, u x * Nx x i π ^ (2 * C.q i π) ≤ C.N i π ^ (2 * C.q i π))
    (hENc : ∀ π, ∑ x, u x * Ncx x π ^ (2 * C.qc π) ≤ C.Nc π ^ (2 * C.qc π))
    (hENt : ∀ π, ∑ x, u x * Ntx x π ^ (2 * C.qt π) ≤ C.Nt π ^ (2 * C.qt π))
    (hENA : ∑ x, u x * NAx x ^ 2 ≤ C.NA ^ 2) (hExs : ∑ x, u x * xsx x ^ 2 ≤ C.xs ^ 2) :
    ∃ s0' eps' : 𝔄 → ℝ,
      (∀ x, Nonempty (Close2G n a2 gb cb ρ0 c (npOf C (Nx x) (Ncx x) (Ntx x) (NAx x) (xsx x))
        (s0' x) σ (eps' x))) ∧
      (∀ x, 1 ≤ s0' x) ∧ (∀ x, 0 ≤ eps' x) ∧ ∑ x, u x * s0' x ≤ s0 ∧ ∑ x, u x * eps' x ≤ eps := by
  obtain ⟨sβ, sgam, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, sNA, sxs, ssW, sμ, sα3, sκ, slam, sη,
    sω⟩ := C.signs
  set τ0 := ∑ π, C.t 0 π with hτ0
  have hτ0n : 0 ≤ τ0 := sum_nonneg fun π _ => (C.t_pos 0 π).le
  have hτn : ∀ i ≤ C.ns, ∑ π, C.t i π ≤ ∑ π, C.t C.ns π := fun i hi =>
    sum_le_sum fun π _ => C.t_mono π hi
  have hτ0l : τ0 < 1 / 2 := (hτn 0 (Nat.zero_le _)).trans_lt C.tau_lt
  have h1τ : 0 < 1 - τ0 := by linarith
  set cc := C.ω * C.sW + 1 with hcc
  have hcc0 : 0 < cc := by positivity
  set R := (1 + C.κ) / C.κ with hR
  let Qx : 𝔄 → ℝ := fun x => QF C.μ cc C.xs C.NA (xsx x) (NAx x)
  have hQx : ∀ x, (C.μ + xsx x + cc * NAx x) ^ 2 ≤ Qx x := fun x => le_QF sμ hcc0 sxs sNA
  have hQ0 : ∀ x, 0 < Qx x := fun x => by
    have := hQx x
    have : 0 < C.μ + xsx x + cc * NAx x := by have := hxsx x; have := hNAx x; positivity
    nlinarith
  let α1 : 𝔄 → ℝ := fun x => √(Qx x / (1 - τ0))
  have hα1 : ∀ x, 0 < α1 x := fun x => Real.sqrt_pos.2 (div_pos (hQ0 x) h1τ)
  have hα1sq : ∀ x, α1 x ^ 2 = Qx x / (1 - τ0) := fun x => Real.sq_sqrt (div_pos (hQ0 x) h1τ).le
  let α2 : 𝔄 → ℝ := fun x => C.κ * (α1 x + C.α3)
  have hα2 : ∀ x, 0 < α2 x := fun x => mul_pos sκ (by linarith [hα1 x])
  let dx : 𝔄 → ℕ → ℝ := fun x => delE C.eb C.ω C.Wc C.θ C.q C.t (Nx x)
  let zc : 𝔄 → ℝ := fun x => zLin C.qc (Ncx x) C.Nc C.ω C.eb C.tc
  let zt : 𝔄 → ℝ := fun x => zLin C.qt (Ntx x) C.Nt C.ω C.eb C.tt
  let Qa : 𝔄 → ℝ := fun x => (1 + C.κ) * ((1 + C.lam) * (Qx x / (1 - τ0)) + (1 + 1 / C.lam) * C.α3 ^ 2)
  have heb0 : 0 < C.eb := (Real.exp_pos _).trans_le C.heb
  have heb1 : 0 ≤ 1 + C.eb := by linarith
  have hW0 : ∀ i, 0 < C.Wc i := fun i => by linarith [C.W_one, C.W_mono (Nat.zero_le i)]
  have hD : ∀ i ≤ C.ns, 0 ≤ Dsh (∑ π, C.t i π) C.μ (C.η + n * C.mc) := fun i hi =>
    Dsh_nonneg (sum_nonneg fun π _ => (C.t_pos i π).le) ((hτn i hi).trans_lt C.tau_lt) sμ.le
      (by positivity)
  have hDz : 0 ≤ Dsh τ0 C.μ 0 := Dsh_nonneg hτ0n hτ0l sμ.le le_rfl
  have hD0 := hD 0 (Nat.zero_le _)
  have hR0 : 0 ≤ R := by positivity
  have cz : 0 ≤ s0Cz n a2 ρ0 c C.η C.μ C.mc C.t R := by
    unfold s0Cz
    have : 0 ≤ (1 + C.η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * C.η * c.m2c := by positivity
    have : 0 ≤ (1 + Dsh (∑ π, C.t 0 π) C.μ (C.η + n * C.mc)) ^ a2 := pow_nonneg (by linarith) _
    have : 0 ≤ 1 + Dsh (∑ π, C.t 0 π) C.μ 0 := by linarith
    positivity
  have cq : 0 ≤ s0Cq n a2 C.η C.μ C.mc C.t := by
    unfold s0Cq
    have : 0 ≤ (1 + Dsh (∑ π, C.t 0 π) C.μ (C.η + n * C.mc)) ^ a2 := pow_nonneg (by linarith) _
    positivity
  have cns : 0 ≤ 1 + 2 * ∑ π, C.t C.ns π := by
    have := sum_nonneg fun π (_ : π ∈ univ) => (C.t_pos C.ns π).le; linarith
  have cw : ∀ i < C.ns, 0 ≤ s0Cw n a2 C.η C.μ C.mc C.t i := fun i hi => by
    unfold s0Cw
    have h1 := hD (i + 1) hi
    have : 0 ≤ 1 + ∑ π, C.t (i + 1) π := by
      have := sum_nonneg fun π (_ : π ∈ univ) => (C.t_pos (i + 1) π).le; linarith
    have : 0 ≤ (1 + Dsh (∑ π, C.t (i + 1) π) C.μ (C.η + n * C.mc)) ^ a2 := pow_nonneg (by linarith) _
    positivity
  have hdx0 : ∀ x i, 0 ≤ dx x i := fun x i => by
    simp only [dx, delE]
    refine add_nonneg (div_nonneg (pow_nonneg heb0.le _) (pow_nonneg (hW0 i).le _))
      (sum_nonneg fun π _ => mul_nonneg ?_ ((even_two_mul _).pow_nonneg _))
    have := (even_two_mul (C.q i π)).pow_nonneg C.ω
    have := hW0 i
    positivity
  have hzl0 : ∀ (q : P → ℕ) (N M : P → ℝ) (tv : P → ℝ), (∀ π, 0 < M π) → (∀ π, 0 < tv π) →
      0 ≤ zLin q N M C.ω C.eb tv := fun q N M tv hM ht => by
    unfold zLin
    refine sum_nonneg fun π _ => ?_
    have := (even_two_mul (q π)).pow_nonneg (N π)
    have := hM π; have := ht π
    positivity
  have hQa0 : ∀ x, 0 ≤ Qa x := fun x => by
    have := hQ0 x
    simp only [Qa]
    positivity
  have hQa : ∀ x, (α1 x + α2 x + C.α3) * (α1 x + C.α3) ≤ Qa x := fun x => by
    have e : (α1 x + α2 x + C.α3) * (α1 x + C.α3) = (1 + C.κ) * (α1 x + C.α3) ^ 2 := by
      simp only [α2]; ring
    rw [e]
    simp only [Qa]
    rw [← hα1sq x]
    exact mul_le_mul_of_nonneg_left (sq_add_le' slam) (by linarith)
  have hr : ∀ x, (α1 x + α2 x + C.α3) / α2 x = R := fun x => by
    have := hα1 x
    have : α1 x + C.α3 ≠ 0 := by linarith
    simp only [α2, hR]
    field_simp
    ring
  refine ⟨fun x => s0G n a2 ρ0 c C.η C.μ C.mc C.ns C.t (dx x) (zc x) (Qa x) R,
    fun x => epsG n c C.η C.μ C.eb C.ns C.t C.Wc C.θ C.tt (dx x C.ns) (zt x), fun x => ?_, fun x => ?_,
    fun x => ?_, ?_, ?_⟩
  · refine ⟨{
      η1 := C.η1, η := C.η, μ := C.μ, ω := C.ω, eb := C.eb, mc := C.mc, sW := C.sW,
      χ := Real.sqrt (Qx x), α1 := α1 x, α2 := α2 x, α3 := C.α3, Lo := C.Lo, sr := C.sr,
      tc := C.tc, tt := C.tt, ns := C.ns, t := C.t, Wc := C.Wc, θ := C.θ, del := dx x,
      gb_nonneg := C.gb_nonneg, gb_lt := C.gb_lt, cb_lt := C.cb_lt,
      signs := ⟨sβ, sgam, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, hNAx x, ssW, sμ, hα1 x, hα2 x, sα3⟩,
      q_pos := C.q_pos, N_pos := hNx x, qc_pos := C.qc_pos, Nc_pos := hNcx x, qt_pos := C.qt_pos,
      Nt_pos := hNtx x, hη1 := C.hη1, hμ := C.hμ, hω := C.hω, heb := C.heb, tc_pos := C.tc_pos,
      tt_pos := C.tt_pos, tc_lt := C.tc_lt, hmc := C.hmc, t_pos := C.t_pos, t_mono := C.t_mono,
      W_mono := C.W_mono, W_one := C.W_one, tau_lt := C.tau_lt, hdel := fun i _ => le_rfl,
      hsW := C.hsW, xs_nn := hxsx x, hχ := ?_, hα1 := ?_, hL := C.hL, hsr := ?_, hα3 := C.hα3,
      hs0 := ?_, hσ := C.hσ, heps := ?_ }⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt (hQx x))
    · rw [Real.sq_sqrt (hQ0 x).le, hα1sq x, div_mul_cancel₀ _ h1τ.ne']
    · show 0 ≤ C.sr ∧ _
      rw [hr x]; exact C.hsr
    · show s0G n a2 ρ0 c C.η C.μ C.mc C.ns C.t (dx x) (zOf (ncOf C.qc (Ncx x)) C.ω C.eb C.tc)
          ((α1 x + α2 x + C.α3) * (α1 x + C.α3)) ((α1 x + α2 x + C.α3) / α2 x) ≤ _
      rw [hr x]
      exact s0G_mono n a2 ρ0 c C.η C.μ C.mc C.ns C.t R
        (zOf_le_zLin C.qc C.Nc_pos sω heb1 C.tc_pos) (hQa x) (fun i _ => le_rfl) cz cq cns cw
    · show epsG n c C.η C.μ C.eb C.ns C.t C.Wc C.θ C.tt (dx x C.ns)
          (zOf (ncOf C.qt (Ntx x)) C.ω C.eb C.tt) ≤ _
      exact epsG_mono n c C.η C.μ C.eb C.ns C.t C.Wc C.θ C.tt le_rfl
        (zOf_le_zLin C.qt C.Nt_pos sω heb1 C.tt_pos) (by linarith) (by linarith) s2t
  · have e : s0G n a2 ρ0 c C.η C.μ C.mc C.ns C.t (fun _ => 0) 0 0 R = 1 := by simp [s0G]
    rw [← e]
    exact s0G_mono n a2 ρ0 c C.η C.μ C.mc C.ns C.t R (hzl0 _ _ _ _ C.Nc_pos C.tc_pos) (hQa0 x)
      (fun i _ => hdx0 x i) cz cq cns cw
  · unfold epsG
    have := hdx0 x C.ns
    have := hzl0 C.qt (Ntx x) C.Nt C.tt C.Nt_pos C.tt_pos
    have : 0 ≤ ∑ π, C.t C.ns π := sum_nonneg fun π _ => (C.t_pos C.ns π).le
    have : 0 ≤ ∑ π, C.tt π := sum_nonneg fun π _ => (C.tt_pos π).le
    have := pow_nonneg heb0.le ((C.θ C.ns + 1) * (C.θ C.ns + 2) / 2)
    have := pow_pos (hW0 C.ns) (C.θ C.ns)
    positivity
  · rw [s0G_E n a2 ρ0 c C.η C.μ C.mc C.ns C.t R u hu]
    refine le_trans (s0G_mono n a2 ρ0 c C.η C.μ C.mc C.ns C.t R
      (E_zLin u hu0 hu C.qc Ncx C.Nc_pos sω heb1 C.tc_pos hENc) ?_
      (fun i _ => E_delE u hu C.eb C.ω C.Wc C.θ C.q C.t Nx C.N i (hW0 i).le (C.t_pos i) (hEN i))
      cz cq cns cw) C.hs0
    have hE := E_QF u hu xsx NAx sμ hcc0 sxs sNA hExs hENA
    have e : ∑ x, u x * Qa x = (1 + C.κ) * ((1 + C.lam) * ((∑ x, u x * Qx x) / (1 - τ0)) +
        (1 + 1 / C.lam) * C.α3 ^ 2) := by
      simp only [Qa]
      have : ∀ x, u x * ((1 + C.κ) * ((1 + C.lam) * (Qx x / (1 - τ0)) + (1 + 1 / C.lam) * C.α3 ^ 2)) =
          (1 + C.κ) * (1 + C.lam) / (1 - τ0) * (u x * Qx x) +
            (1 + C.κ) * (1 + 1 / C.lam) * C.α3 ^ 2 * u x := fun x => by field_simp
      simp only [this, sum_add_distrib, ← mul_sum, hu, mul_one]
      field_simp
    rw [e]
    have : (∑ x, u x * Qx x) / (1 - τ0) ≤ (C.μ + C.xs + (C.ω * C.sW + 1) * C.NA) ^ 2 / (1 - τ0) :=
      div_le_div_of_nonneg_right hE h1τ.le
    gcongr
  · rw [epsG_E u hu]
    exact le_trans (epsG_mono n c C.η C.μ C.eb C.ns C.t C.Wc C.θ C.tt
      (E_delE u hu C.eb C.ω C.Wc C.θ C.q C.t Nx C.N C.ns (hW0 C.ns).le (C.t_pos C.ns) (hEN C.ns))
      (E_zLin u hu0 hu C.qt Ntx C.Nt_pos sω heb1 C.tt_pos hENt) (by linarith) (by linarith) s2t) C.heps

end MoulinTracked.Proof.Signs
