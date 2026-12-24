import Moulin.Proof.Renyi.AdXiScal
import Moulin.Proof.Renyi.AdXiStep
import Moulin.Proof.Renyi.AdXiTay

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

lemma sqn_eq_sq (v : ι → ℝ) : sqn v = sq v := rfl

lemma cosh_le_of {x y ch : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : Real.cosh y ≤ ch) : Real.cosh x ≤ ch :=
  (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)).trans h

lemma sqrt_mono_k {a b : ℝ} (k : ℕ) (h : a ≤ b) : √(a * k) ≤ √(b * k) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))

lemma allEv_qP (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (dd : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) : AllEv (Y.I j) (qP ρ Smax gb A s (FP dd U 1 k)) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => allEv_FP dd U k m hm i (mem_univ i)

lemma allEv_qQ (s : St ι J V) {j : J} (hd : s.1 j = none) (dd : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) :
    AllEv (Y.I j) (qQ Y s (FP dd U 1 k)) :=
  allEv_res (I_sub_unt hd) fun m hm i _ => allEv_FP dd U k m hm i (mem_univ i)

set_option maxHeartbeats 1000000 in
theorem step_E2 {ρ Smax gb β gam ψ1 ch la : ℝ} {A : Acts Y V} (dd : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Flat U) (k : ℕ) (hvt : ∀ j b, sq (A.vt ρ j b) ≤ β)
    (hgam : ∀ j b, A.g j b / (1 - A.g j b) ≤ gam) (hgam0 : 0 ≤ gam) (hg0 : ∀ j b, 0 ≤ A.g j b)
    (hgb : ∀ j b, A.g j b ≤ gb) (hg1 : ∀ j b, A.g j b < 1) (hψ0 : 0 ≤ ψ1)
    (hψ : ∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hla : 0 < la) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) :
    A.g j b * ∫ z, E2 ρ Smax gb A (FP dd U 1 k) (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A (FP dd U 1 k) (rejU s j b) ≤
      (1 + la) * E2 ρ Smax gb A (FP dd U 1 k) s +
        β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
          NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) (FP dd U 1 k))) s +
        (1 + 1 / la) * 17 * ψ1 ^ 2 * NP ρ Smax gb A 1 (wick (FP dd U 1 k)) s := by
  set p := FP dd U 1 k
  set q := qP ρ Smax gb A s p
  set q0 := qQ Y s p
  set v := A.vt ρ j b
  set I := Y.I j
  set g := A.g j b
  set gm := g / (1 - g)
  set x := √(sqn v * k)
  set t := nn (dv v q)
  have hIU : I ⊆ Unt Y s.1 := I_sub_unt hd
  have hq : Dg k q := Dg_res _ _ (totalDegree_FP dd U k)
  have hAE := allEv_qP ρ Smax gb A s hd dd U k
  have hAE0 := allEv_qQ (Y := Y) s hd dd U k
  have hvI : ∀ i, i ∉ I → v i = 0 := fun i hi => vt_supp A ρ j b hi
  have hvI' : ∀ i, i ∉ I → (-v) i = 0 := fun i hi => by simp [hvI i hi]
  have hsym : ∀ a ∈ I, ∀ b' ∈ I, lin (Grad.sw a b') q = q := fun a ha b' hb' => by
    simp only [q, qP]
    rw [res_lin_sw (off_P ρ Smax gb A s) (hIU ha) (hIU hb'), sym_FP dd hU k]
  have iso := fis_dv_iso alg hAE hsym hvI (Y.rep_mem j)
  have hNj : NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s = fis (pderiv (Y.rep j) q) (pderiv (Y.rep j) q) := by
    rw [NP_eq]; simp only [q, qP]; rw [res_pderiv (off_P ρ Smax gb A s) (hIU (Y.rep_mem j))]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ β * k := by
    rw [Real.sq_sqrt (mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg k))]
    exact mul_le_mul_of_nonneg_right (hvt j b) (Nat.cast_nonneg k)
  have hC : Real.cosh x ≤ ch := cosh_le_of hx0 (sqrt_mono_k k (hvt j b)) hch
  have hC0 : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have ht0 : 0 ≤ t := nn_nonneg _
  have ht2 : t ^ 2 ≤ β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s := by
    rw [hNj, nn_sq alg, iso]
    exact mul_le_mul_of_nonneg_right (hvt j b) (alg.nonneg _)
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
      ≤ g * ((nn (q - q0) + Aq) ^ 2 + (Real.cosh x * t) ^ 2) + (1 - g) * (nn (q - q0) + gm * Aq + ψ1 * nn q) ^ 2 := by
        gcongr
    _ ≤ (1 + la) * nn (q - q0) ^ 2 + g * (Real.cosh x * t) ^ 2 + (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 +
          (1 + 1 / la) * 17 * ψ1 ^ 2 * nn q ^ 2 := hstep
    _ ≤ _ := by
        have hN0 : 0 ≤ NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s := by rw [hNj]; exact alg.nonneg _
        have hla' : 0 ≤ (1 + 1 / la) := by positivity
        have k1 : g * (Real.cosh x * t) ^ 2 ≤ gb * (ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s)) := by
          have : (Real.cosh x * t) ^ 2 ≤ ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s) := by
            rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ hC0 hC 2) ht2 (sq_nonneg t) (sq_nonneg ch)
          exact mul_le_mul (hgb j b) this (sq_nonneg _) (hg.trans (hgb j b))
        have k2 : (1 + 1 / la) * (17 / 16) * gm * Aq ^ 2 ≤
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s) := by
          have hAq : Aq ^ 2 = x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 := by simp only [Aq]; ring
          rw [hAq]
          have hgm0 : 0 ≤ gm := div_nonneg hg h1g
          have e3 : x ^ 2 / 4 * Real.cosh x ^ 2 * t ^ 2 ≤ β * k / 4 * ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s) := by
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
            _ ≤ (1 + 1 / la) * (17 / 16) * gam * (β * k / 4 * ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s)) := by
                gcongr
            _ = _ := by ring
        have eq : gb * (ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s)) +
            (1 + 1 / la) * (17 / 16) * gam * (β * k / 4) * ch ^ 2 * (β * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s) =
            β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
              NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s := by ring
        linarith [k1, k2]

theorem step_N {ρ Smax gb β ω1 ch lam2 : ℝ} {A : Acts Y V} (k : ℕ) (hvt : ∀ j b, sq (A.vt ρ j b) ≤ β)
    (hg0 : ∀ j b, 0 ≤ A.g j b) (hgb : ∀ j b, A.g j b ≤ gb) (hg1 : ∀ j b, A.g j b < 1) (hω0 : 0 ≤ ω1)
    (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hl1 : ω1 ^ 2 ≤ lam2)
    (hl2 : gb * (2 * ch ^ 2 - 1) + (1 - gb) * ω1 ^ 2 ≤ lam2) (s : St ι J V) {j : J}
    (hd : s.1 j = none) (b : V) (r : MP ι) (hr : r.totalDegree ≤ k) (hev : AllEv (Y.I j) r) :
    A.g j b * ∫ z, NP ρ Smax gb A 1 (wick r) (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * NP ρ Smax gb A 1 (wick r) (rejU s j b) ≤
      lam2 * NP ρ Smax gb A 1 (wick r) s := by
  set q := qP ρ Smax gb A s r
  set v := A.vt ρ j b
  set x := √(sqn v * k)
  have hq : Dg k q := Dg_res _ _ hr
  have hAE : AllEv (Y.I j) q := allEv_res (I_sub_unt hd) hev
  have hvI : ∀ i, i ∉ Y.I j → v i = 0 := fun i hi => vt_supp A ρ j b hi
  have hvI' : ∀ i, i ∉ Y.I j → (-v) i = 0 := fun i hi => by simp [hvI i hi]
  have hgr := grow_le alg hq hvI' hAE.evI
  rw [sqn_neg] at hgr
  rw [NP_acc ρ Smax gb A r s hd b]
  have hrj := NP_rej ρ Smax gb A r s hd b hω0 (hW j b)
  rw [NP_eq ρ Smax gb A r s]
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hC : Real.cosh x ≤ ch := cosh_le_of hx0 (sqrt_mono_k k (hvt j b)) hch
  have hC0 : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have hN0 := alg.nonneg q
  have hcc : 2 * Real.cosh x ^ 2 - 1 ≤ 2 * ch ^ 2 - 1 := by
    have := pow_le_pow_left₀ hC0 hC 2; linarith
  have hg := hg0 j b
  have h1g : 0 ≤ 1 - A.g j b := by linarith [hg1 j b]
  have a1 : A.g j b * fis (transl (-v) q) (transl (-v) q) ≤ A.g j b * ((2 * ch ^ 2 - 1) * fis q q) :=
    mul_le_mul_of_nonneg_left (hgr.trans (mul_le_mul_of_nonneg_right hcc hN0)) hg
  have a2 := mul_le_mul_of_nonneg_left hrj h1g
  have key : A.g j b * (2 * ch ^ 2 - 1) + (1 - A.g j b) * ω1 ^ 2 ≤ lam2 := by
    have hgb' := hgb j b
    by_cases hc : ω1 ^ 2 ≤ 2 * ch ^ 2 - 1
    · nlinarith
    · push Not at hc; nlinarith
  have a3 := mul_le_mul_of_nonneg_right key hN0
  calc A.g j b * fis (transl (-v) q) (transl (-v) q) + (1 - A.g j b) * NP ρ Smax gb A 1 (wick r) (rejU s j b)
      ≤ A.g j b * ((2 * ch ^ 2 - 1) * fis q q) + (1 - A.g j b) * (ω1 ^ 2 * fis q q) := add_le_add a1 a2
    _ = (A.g j b * (2 * ch ^ 2 - 1) + (1 - A.g j b) * ω1 ^ 2) * fis q q := by ring
    _ ≤ lam2 * fis q q := a3

end Moulin.Proof.Renyi.Ad.XiP
