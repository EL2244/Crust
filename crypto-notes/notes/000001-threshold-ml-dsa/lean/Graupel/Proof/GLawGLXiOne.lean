import Graupel.Proof.GLawGLXiStep
import Graupel.Proof.Rejection.AdXiOne
import Graupel.Proof.Rejection.AdXiScal
import Graupel.Proof.Rejection.AdXiTay
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LXiP

open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU Tame Unt RejC AccC uD TQ QQ tame_TQ tame_wl)
open Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd Mldsa.LawG.Ad.PrimP Mldsa.LawG.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {U : Type}
variable {Y : Layout ι J}

lemma allEv_qPL (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (dd : ℕ → ℝ) (Um : Matrix ι ι ℝ) (k : ℕ) : AllEv (Y.I j) (qPL ρ B W s (FP dd Um 1 k)) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => allEv_FP dd Um k m hm i (mem_univ i)

lemma allEv_qQL (s : St ι J U) {j : J} (hd : s.1 j = none) (dd : ℕ → ℝ) (Um : Matrix ι ι ℝ) (k : ℕ) :
    AllEv (Y.I j) (qQ Y s (FP dd Um 1 k)) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => allEv_FP dd Um k m hm i (mem_univ i)

set_option maxHeartbeats 1000000 in
theorem step_E2L {ρ gb β gam ψ1 ch la : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W)
    (dd : ℕ → ℝ) {Um : Matrix ι ι ℝ}
    (hU : Flat Um) (k : ℕ) (hvt : ∀ j b, normSq (B.vt ρ j b) ≤ β)
    (hgam : ∀ j b, B.g j b / (1 - B.g j b) ≤ gam) (hgam0 : 0 ≤ gam) (hg0 : ∀ j b, 0 ≤ B.g j b)
    (hgb : ∀ j b, B.g j b ≤ gb) (hg1 : ∀ j b, B.g j b < 1) (hψ0 : 0 ≤ ψ1)
    (hψ : ∀ j b, ∫ y, (W j b y - W0 ρ B j b y) ^ 2 ∂(gaussian ι) ≤ ψ1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hla : 0 < la) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) :
    B.g j b * ∫ z, E2L ρ B W (FP dd Um 1 k) (accU Y s j b z) ∂(gaussian ι) +
        (1 - B.g j b) * E2L ρ B W (FP dd Um 1 k) (rejU s j b) ≤
      (1 + la) * E2L ρ B W (FP dd Um 1 k) s +
        β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
          NP ρ B W 1 (wick (pderiv (Y.rep j) (FP dd Um 1 k))) s +
        (1 + 1 / la) * 17 * ψ1 ^ 2 * NP ρ B W 1 (wick (FP dd Um 1 k)) s := by
  set p := FP dd Um 1 k
  set q := qPL ρ B W s p
  set q0 := qQ Y s p
  set v := B.vt ρ j b
  set I := Y.I j
  set g := B.g j b
  set gm := g / (1 - g)
  set x := √(sqn v * k)
  set t := nn (dv v q)
  have hIU : I ⊆ Unt Y s.1 := I_sub_unt hd
  have hq : Dg k q := Dg_res _ _ (totalDegree_FP dd Um k)
  have hAE := allEv_qPL ρ B W s hd dd Um k
  have hAE0 := allEv_qQL (Y := Y) s hd dd Um k
  have hvI : ∀ i, i ∉ I → v i = 0 := fun i hi => vt_supp B ρ j b hi
  have hvI' : ∀ i, i ∉ I → (-v) i = 0 := fun i hi => by simp [hvI i hi]
  have hsym : ∀ a ∈ I, ∀ b' ∈ I, lin (Grad.sw a b') q = q := fun a ha b' hb' => by
    simp only [q, qPL]
    rw [res_lin_sw (off_PL ρ B W s) (hIU ha) (hIU hb'), sym_FP dd hU k]
  have iso := fis_dv_iso alg hAE hsym hvI (Y.rep_mem j)
  have hNj : NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s = fis (pderiv (Y.rep j) q) (pderiv (Y.rep j) q) := by
    rw [NPL_eq hF]; simp only [q, qPL]; rw [res_pderiv (off_PL ρ B W s) (hIU (Y.rep_mem j))]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ β * k := by
    rw [Real.sq_sqrt (mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg k))]
    exact mul_le_mul_of_nonneg_right (hvt j b) (Nat.cast_nonneg k)
  have hC : Real.cosh x ≤ ch := cosh_le_of hx0 (sqrt_mono_k k (hvt j b)) hch
  have hC0 : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have ht0 : 0 ≤ t := nn_nonneg _
  have ht2 : t ^ 2 ≤ β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s := by
    rw [hNj, nn_sq alg, iso]
    exact mul_le_mul_of_nonneg_right (hvt j b) (alg.nonneg _)
  have hacc := acc_le alg hq hvI' hAE.evI hAE0.evI
  rw [sqn_neg, dv_neg, nn_neg] at hacc
  rw [E2L_acc hF p s hd b]
  have hrej := E2L_rej hF p s hd b (hg0 j b) (hg1 j b) hψ0 (hψ j b) hAE.evI
  have hsd := nn_sd_le alg hq v
  set Aq := x / 2 * Real.cosh x * t
  have hA0 : 0 ≤ Aq := by positivity
  have hrej' : E2L ρ B W p (rejU s j b) ≤ (nn (q - q0) + gm * Aq + ψ1 * nn q) ^ 2 := by
    refine hrej.trans ?_
    have hgm0 : 0 ≤ gm := div_nonneg (hg0 j b) (by linarith [hg1 j b])
    have := mul_le_mul_of_nonneg_left hsd hgm0
    have h0 : 0 ≤ nn (q - q0) + gm * nn (Chi.sd v q) + ψ1 * nn q := by
      have := nn_nonneg (Chi.sd v q); have := nn_nonneg (q - q0); have := nn_nonneg q; positivity
    gcongr
  have hstep := scal_step (nn_nonneg (q - q0)) hA0 (nn_nonneg q) (hg0 j b) (hg1 j b) rfl hla hψ0
    (B := Real.cosh x * t)
  have hE2s : E2L ρ B W p s = nn (q - q0) ^ 2 := by rw [E2L_eq hF, nn_sq alg]
  have hNs : NP ρ B W 1 (wick p) s = nn q ^ 2 := by rw [NPL_eq hF, nn_sq alg]
  rw [hE2s, hNs]
  have hg := hg0 j b
  have h1g : 0 ≤ 1 - g := by linarith [hg1 j b]
  calc g * fis (transl (-v) q - q0) (transl (-v) q - q0) + (1 - g) * E2L ρ B W p (rejU s j b)
      ≤ g * ((nn (q - q0) + Aq) ^ 2 + (Real.cosh x * t) ^ 2) + (1 - g) * (nn (q - q0) + gm * Aq + ψ1 * nn q) ^ 2 := by
        gcongr
    _ ≤ (1 + la) * nn (q - q0) ^ 2 + g * (Real.cosh x * t) ^ 2 + (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 +
          (1 + 1 / la) * 17 * ψ1 ^ 2 * nn q ^ 2 := hstep
    _ ≤ _ := by
        have hN0 : 0 ≤ NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s := by rw [hNj]; exact alg.nonneg _
        have hla' : 0 ≤ (1 + 1 / la) := by positivity
        have k1 : g * (Real.cosh x * t) ^ 2 ≤ gb * (ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s)) := by
          have : (Real.cosh x * t) ^ 2 ≤ ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s) := by
            rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ hC0 hC 2) ht2 (sq_nonneg t) (sq_nonneg ch)
          exact mul_le_mul (hgb j b) this (sq_nonneg _) (hg.trans (hgb j b))
        have k2 : (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 ≤
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s) := by
          have hAq : Aq ^ 2 = x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 := by simp only [Aq]; ring
          rw [hAq]
          have hgm0 : 0 ≤ gm := div_nonneg hg h1g
          have e3 : x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 ≤ β * k / 4 * ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s) := by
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
            _ ≤ (1 + 1 / la) * (17 / 16) * gam * (β * k / 4 * ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s)) := by
                gcongr
            _ = _ := by ring
        have eq : gb * (ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s)) +
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (β * NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s) =
            β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
              NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s := by ring
        linarith [k1, k2]

theorem step_NL {ρ gb β ω1 ch lam2 : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W)
    (k : ℕ) (hvt : ∀ j b, normSq (B.vt ρ j b) ≤ β)
    (hg0 : ∀ j b, 0 ≤ B.g j b) (hgb : ∀ j b, B.g j b ≤ gb) (hg1 : ∀ j b, B.g j b < 1) (hω0 : 0 ≤ ω1)
    (hW : ∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hl1 : ω1 ^ 2 ≤ lam2)
    (hl2 : gb * (2 * ch ^ 2 - 1) + (1 - gb) * ω1 ^ 2 ≤ lam2) (s : St ι J U) {j : J}
    (hd : s.1 j = none) (b : U) (r : MP ι) (hr : r.totalDegree ≤ k) (hev : AllEv (Y.I j) r) :
    B.g j b * ∫ z, NP ρ B W 1 (wick r) (accU Y s j b z) ∂(gaussian ι) +
        (1 - B.g j b) * NP ρ B W 1 (wick r) (rejU s j b) ≤
      lam2 * NP ρ B W 1 (wick r) s := by
  set q := qPL ρ B W s r
  set v := B.vt ρ j b
  set x := √(sqn v * k)
  have hq : Dg k q := Dg_res _ _ hr
  have hAE : AllEv (Y.I j) q := allEv_res (I_sub_unt hd) hev
  have hvI : ∀ i, i ∉ Y.I j → v i = 0 := fun i hi => vt_supp B ρ j b hi
  have hvI' : ∀ i, i ∉ Y.I j → (-v) i = 0 := fun i hi => by simp [hvI i hi]
  have hgr := grow_le alg hq hvI' hAE.evI
  rw [sqn_neg] at hgr
  rw [NPL_acc hF r s hd b]
  have hrj := NPL_rej hF r s hd b hω0 (hW j b)
  rw [NPL_eq hF r s]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hC : Real.cosh x ≤ ch := cosh_le_of hx0 (sqrt_mono_k k (hvt j b)) hch
  have hC0 : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have hN0 := alg.nonneg q
  have hcc : 2 * Real.cosh x ^ 2 - 1 ≤ 2 * ch ^ 2 - 1 := by
    have := pow_le_pow_left₀ hC0 hC 2; linarith
  have hg := hg0 j b
  have h1g : 0 ≤ 1 - B.g j b := by linarith [hg1 j b]
  have a1 : B.g j b * fis (transl (-v) q) (transl (-v) q) ≤ B.g j b * ((2 * ch ^ 2 - 1) * fis q q) :=
    mul_le_mul_of_nonneg_left (hgr.trans (mul_le_mul_of_nonneg_right hcc hN0)) hg
  have a2 := mul_le_mul_of_nonneg_left hrj h1g
  have key : B.g j b * (2 * ch ^ 2 - 1) + (1 - B.g j b) * ω1 ^ 2 ≤ lam2 := by
    have hgb' := hgb j b
    by_cases hc : ω1 ^ 2 ≤ 2 * ch ^ 2 - 1
    · nlinarith
    · push Not at hc; nlinarith
  have a3 := mul_le_mul_of_nonneg_right key hN0
  calc B.g j b * fis (transl (-v) q) (transl (-v) q) + (1 - B.g j b) * NP ρ B W 1 (wick r) (rejU s j b)
      ≤ B.g j b * ((2 * ch ^ 2 - 1) * fis q q) + (1 - B.g j b) * (ω1 ^ 2 * fis q q) := add_le_add a1 a2
    _ = (B.g j b * (2 * ch ^ 2 - 1) + (1 - B.g j b) * ω1 ^ 2) * fis q q := by ring
    _ ≤ lam2 * fis q q := a3

end Mldsa.LawG.Lb.LXiP
