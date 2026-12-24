import Moulin.Proof.Renyi.AdXi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiG

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP Moulin.Proof.Renyi.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

theorem fis_dv_sum (A : Alg ι) {I : Finset ι} {q : MP ι} (hq : AllEv I q) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) :
    fis (dv v q) (dv v q) = ∑ i ∈ I, v i ^ 2 * fis (pderiv i q) (pderiv i q) := by
  have horth : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
      fis (v i • pderiv i q) (v i' • pderiv i' q) = 0 := by
    intro i hi i' hi' hne
    rw [A.smul_left, A.smul_right]
    suffices h : fis (pderiv i q) (pderiv i' q) = 0 by rw [h]; ring
    unfold fis
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 := hq _ (mem_support_pderiv hm) i hi
    have : (pderiv i' q).coeff m = 0 := by
      by_contra hc
      have hm2 := hq _ (mem_support_pderiv (mem_support_iff.2 hc)) i hi
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hne.symm,
        add_zero] at hm1 hm2
      exact (Nat.not_even_iff_odd.2 (Nat.odd_add_one.2 (Nat.not_odd_iff_even.2 hm2))) hm1
    rw [this, mul_zero]
  rw [dv_supp hv, A.pyth I _ horth]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.smul_left, A.smul_right]; ring

lemma allEv_qP' (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) {j : J} (hd : s.1 j = none)
    {p : MP ι} (hpe : AllEv univ p) : AllEv (Y.I j) (qP ρ Smax gb A s p) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => hpe m hm i (mem_univ i)

lemma allEv_qQ' (s : St ι J V) {j : J} (hd : s.1 j = none) {p : MP ι} (hpe : AllEv univ p) :
    AllEv (Y.I j) (qQ Y s p) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => hpe m hm i (mem_univ i)

set_option maxHeartbeats 1000000 in
theorem step_E2G {ρ Smax gb β vb2 gam ψ1 ch la : ℝ} {A : Acts Y V} {p : MP ι} {k : ℕ}
    (hpd : p.totalDegree ≤ k) (hpe : AllEv univ p) (hvt : ∀ j b, sq (A.vt ρ j b) ≤ β)
    (hvb : ∀ j b i, A.vt ρ j b i ^ 2 ≤ vb2)
    (hgam : ∀ j b, A.g j b / (1 - A.g j b) ≤ gam) (hgam0 : 0 ≤ gam) (hg0 : ∀ j b, 0 ≤ A.g j b)
    (hgb : ∀ j b, A.g j b ≤ gb) (hg1 : ∀ j b, A.g j b < 1) (hψ0 : 0 ≤ ψ1)
    (hψ : ∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hla : 0 < la) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) :
    A.g j b * ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A p (rejU s j b) ≤
      (1 + la) * E2 ρ Smax gb A p s +
        vb2 * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
          ∑ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s +
        (1 + 1 / la) * 17 * ψ1 ^ 2 * NP ρ Smax gb A 1 (wick p) s := by
  set q := qP ρ Smax gb A s p
  set q0 := qQ Y s p
  set v := A.vt ρ j b
  set I := Y.I j
  set g := A.g j b
  set gm := g / (1 - g)
  set x := √(sqn v * k)
  set t := nn (dv v q)
  set SN := ∑ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s with hSN
  have hIU : I ⊆ Unt Y s.1 := I_sub_unt hd
  have hq : Dg k q := Dg_res _ _ hpd
  have hAE := allEv_qP' ρ Smax gb A s hd hpe
  have hAE0 := allEv_qQ' (Y := Y) s hd hpe
  have hvI : ∀ i, i ∉ I → v i = 0 := fun i hi => vt_supp A ρ j b hi
  have hvI' : ∀ i, i ∉ I → (-v) i = 0 := fun i hi => by simp [hvI i hi]
  have hNi : ∀ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s = fis (pderiv i q) (pderiv i q) := by
    intro i hi
    rw [NP_eq]; simp only [q, qP]; rw [res_pderiv (off_P ρ Smax gb A s) (hIU hi)]
  have hSN0 : 0 ≤ SN := Finset.sum_nonneg fun i _ => NP_nonneg _ _ _ _ _ _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hC : Real.cosh x ≤ ch := cosh_le_of hx0 (sqrt_mono_k k (hvt j b)) hch
  have hC0 : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have ht0 : 0 ≤ t := nn_nonneg _
  have ht2 : t ^ 2 ≤ vb2 * SN := by
    rw [nn_sq alg, fis_dv_sum alg hAE hvI, hSN, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hNi i hi]
    exact mul_le_mul_of_nonneg_right (hvb j b i) (alg.nonneg _)
  have hacc := acc_le alg hq hvI' hAE.evI hAE0.evI
  rw [sqn_neg, dv_neg, nn_neg] at hacc
  rw [E2_acc ρ Smax gb A p s hd b]
  have hrej := E2_rej ρ Smax gb A p s hd b (hg0 j b) (hg1 j b) hψ0 (hψ j b) hAE.evI
  have hsd := nn_sd_le alg hq v
  set Aq := x / 2 * Real.cosh x * t
  have hA0 : 0 ≤ Aq := by positivity
  have hrej' : E2 ρ Smax gb A p (rejU s j b) ≤ (nn (q - q0) + gm * Aq + ψ1 * nn q) ^ 2 := by
    refine hrej.trans ?_
    have hgm0 : 0 ≤ gm := div_nonneg (hg0 j b) (by linarith [hg1 j b])
    have := mul_le_mul_of_nonneg_left hsd hgm0
    have h0 : 0 ≤ nn (q - q0) + gm * nn (Chi.sd v q) + ψ1 * nn q := by
      have := nn_nonneg (Chi.sd v q); have := nn_nonneg (q - q0); have := nn_nonneg q; positivity
    gcongr
  have hstep := scal_step (nn_nonneg (q - q0)) hA0 (nn_nonneg q) (hg0 j b) (hg1 j b) rfl hla hψ0
    (B := Real.cosh x * t)
  have hE2s : E2 ρ Smax gb A p s = nn (q - q0) ^ 2 := by rw [E2_eq, nn_sq alg]
  have hNs : NP ρ Smax gb A 1 (wick p) s = nn q ^ 2 := by rw [NP_eq, nn_sq alg]
  rw [hE2s, hNs]
  have hg := hg0 j b
  have h1g : 0 ≤ 1 - g := by linarith [hg1 j b]
  calc g * fis (transl (-v) q - q0) (transl (-v) q - q0) + (1 - g) * E2 ρ Smax gb A p (rejU s j b)
      ≤ g * ((nn (q - q0) + Aq) ^ 2 + (Real.cosh x * t) ^ 2) +
          (1 - g) * (nn (q - q0) + gm * Aq + ψ1 * nn q) ^ 2 := by
        gcongr
    _ ≤ (1 + la) * nn (q - q0) ^ 2 + g * (Real.cosh x * t) ^ 2 + (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 +
          (1 + 1 / la) * 17 * ψ1 ^ 2 * nn q ^ 2 := hstep
    _ ≤ _ := by
        have hla' : 0 ≤ (1 + 1 / la) := by positivity
        have k1 : g * (Real.cosh x * t) ^ 2 ≤ gb * (ch ^ 2 * (vb2 * SN)) := by
          have : (Real.cosh x * t) ^ 2 ≤ ch ^ 2 * (vb2 * SN) := by
            rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ hC0 hC 2) ht2 (sq_nonneg t) (sq_nonneg ch)
          exact mul_le_mul (hgb j b) this (sq_nonneg _) (hg.trans (hgb j b))
        have k2 : (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 ≤
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (vb2 * SN) := by
          have hAq : Aq ^ 2 = x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 := by simp only [Aq]; ring
          rw [hAq]
          have hgm0 : 0 ≤ gm := div_nonneg hg h1g
          have hx2 : x ^ 2 ≤ β * k := by
            rw [Real.sq_sqrt (mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg k))]
            exact mul_le_mul_of_nonneg_right (hvt j b) (Nat.cast_nonneg k)
          have e3 : x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 ≤ β * k / 4 * ch ^ 2 * (vb2 * SN) := by
            have := pow_le_pow_left₀ hC0 hC 2
            have h4 : 0 ≤ x ^ 2 / 4 := by positivity
            calc x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 ≤ β * k / 4 * Real.cosh x ^ 2 * t ^ 2 := by gcongr
              _ ≤ β * k / 4 * ch ^ 2 * t ^ 2 := by
                  have : 0 ≤ β * k / 4 := by have := sq_nonneg x; linarith
                  gcongr
              _ ≤ _ := by
                  have hbk : 0 ≤ β * k / 4 := by nlinarith [sq_nonneg x]
                  have : 0 ≤ β * k / 4 * ch ^ 2 := mul_nonneg hbk (sq_nonneg ch)
                  gcongr
          calc (1 + 1 / la) * (17 / 16) * gm * (x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2)
              ≤ (1 + 1 / la) * (17 / 16) * gam * (x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2) := by
                gcongr; exact hgam j b
            _ ≤ (1 + 1 / la) * (17 / 16) * gam * (β * k / 4 * ch ^ 2 * (vb2 * SN)) := by
                gcongr
            _ = _ := by ring
        have eq : gb * (ch ^ 2 * (vb2 * SN)) +
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (vb2 * SN) =
            vb2 * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * SN := by ring
        linarith [k1, k2]

end Moulin.Proof.Renyi.Ad.XiG
