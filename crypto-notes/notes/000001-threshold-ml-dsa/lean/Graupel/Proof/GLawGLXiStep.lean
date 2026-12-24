import Graupel.Proof.GLawGLLin
import Graupel.Proof.Rejection.AdXiRes
import Graupel.Proof.Rejection.AsmChiMarg
import Graupel.Proof.Rejection.AsmChiPeel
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

noncomputable def qPL (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (s : St ι J U) (p : MP ι) :
    MP ι :=
  res (kap Y s.1 (WD W s.1) (uD ρ B s.1) s.2) (Unt Y s.1) p

theorem TP_resL {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (s : St ι J U)
    (p : MP ι) (z : ι → ℝ) :
    TP ρ B W s.1 (wick p) (merge (Unt Y s.1) s.2 z) = wick (qPL ρ B W s p) z := by
  unfold TP qPL
  exact mg_res s.1 (LinP.tame_WD hF.tame s.1) (LinP.dep_WD hF.dep s.1)
    (fun i hi => uD_supp ρ B s.1 hi) p s.2 z

lemma off_PL (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (s : St ι J U) :
    Off (kap Y s.1 (WD W s.1) (uD ρ B s.1) s.2) (Unt Y s.1) := kap_off _ _ _ _

noncomputable def E2L (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (p : MP ι) (s : St ι J U) : ℝ :=
  LawG.mg (Unt Y s.1) (fun w => (TP ρ B W s.1 (wick p) w - TQ Y s.1 (wick p) w) ^ 2) s.2

lemma mg_apply (T : Finset ι) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    LawG.mg T f y = ∫ z, f (merge T y z) ∂(gaussian ι) := rfl

lemma int_sq_wick (q : MP ι) : ∫ z, wick q z ^ 2 ∂(gaussian ι) = fis q q := by
  rw [← (wickS0 ι).inner]; congr 1; funext z; ring

theorem E2L_eq {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι)
    (s : St ι J U) :
    E2L ρ B W p s = fis (qPL ρ B W s p - qQ Y s p) (qPL ρ B W s p - qQ Y s p) := by
  unfold E2L
  rw [mg_apply, ← int_sq_wick]
  congr 1; funext z
  rw [TP_resL hF, TQ_res, (wickS0 ι).sub]

theorem NPL_eq {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι)
    (s : St ι J U) :
    NP ρ B W 1 (wick p) s = fis (qPL ρ B W s p) (qPL ρ B W s p) := by
  unfold NP
  rw [mg_apply, ← int_sq_wick]
  congr 1; funext z
  rw [TP_resL hF]

lemma vt_off_unt {ρ : ℝ} {B : Acts Y U} {d : Dst J U} {j : J} (hd : d j = none) (b : U) :
    ∀ i, i ∉ Unt Y d → B.vt ρ j b i = 0 := fun i hi =>
  vt_supp B ρ j b fun h => hi (I_sub_unt hd h)

lemma tame_E2fL {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (d : Dst J U) :
    Tame fun w => (TP ρ B W d (wick p) w - TQ Y d (wick p) w) ^ 2 :=
  ((LinP.tame_TP hF d (tame_wick p)).sub (tame_TQ d (tame_wick p))).pow 2

lemma int_acc_mg {d : Dst J U} {j : J} (hd : d j = none) (b : U) {Φ : (ι → ℝ) → ℝ} (hΦ : Tame Φ)
    (y : ι → ℝ) :
    ∫ z, LawG.mg (Unt Y (Function.update d j (some (b, true)))) Φ (merge (Y.I j) y z) ∂(gaussian ι) =
      LawG.mg (Unt Y d) Φ y := by
  rw [← mg_apply, mg_mg _ _ hΦ, ← unt_acc d j hd b]

theorem E2L_acc {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) :
    ∫ z, E2L ρ B W p (accU Y s j b z) ∂(gaussian ι) =
      fis (transl (-B.vt ρ j b) (qPL ρ B W s p) - qQ Y s p)
        (transl (-B.vt ρ j b) (qPL ρ B W s p) - qQ Y s p) := by
  set Φ : (ι → ℝ) → ℝ := fun w =>
    (TP ρ B W s.1 (wick p) (w - B.vt ρ j b) - TQ Y s.1 (wick p) w) ^ 2 with hΦ
  have hT : Tame Φ := (((LinP.tame_TP hF s.1 (tame_wick p)).comp_sub _).sub
    (tame_TQ s.1 (tame_wick p))).pow 2
  have e1 : ∀ z, E2L ρ B W p (accU Y s j b z) =
      LawG.mg (Unt Y (Function.update s.1 j (some (b, true)))) Φ (merge (Y.I j) s.2 z) := by
    intro z
    unfold E2L accU
    congr 1; funext w
    rw [LinP.TP_acc hF s.1 j hd b, TQ_acc s.1 j hd b]
  simp only [e1]
  rw [int_acc_mg hd b hT, mg_apply, ← int_sq_wick]
  congr 1; funext z
  simp only [hΦ]
  rw [← merge_sub_of_zero_off (vt_off_unt hd b), TP_resL hF, TQ_res, (wickS0 ι).sub,
    (wickS0 ι).transl, ← sub_eq_add_neg]

theorem NPL_acc {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) :
    ∫ z, NP ρ B W 1 (wick p) (accU Y s j b z) ∂(gaussian ι) =
      fis (transl (-B.vt ρ j b) (qPL ρ B W s p)) (transl (-B.vt ρ j b) (qPL ρ B W s p)) := by
  set Φ : (ι → ℝ) → ℝ := fun w => TP ρ B W s.1 (wick p) (w - B.vt ρ j b) ^ (2 * 1) with hΦ
  have hT : Tame Φ := ((LinP.tame_TP hF s.1 (tame_wick p)).comp_sub _).pow _
  have e1 : ∀ z, NP ρ B W 1 (wick p) (accU Y s j b z) =
      LawG.mg (Unt Y (Function.update s.1 j (some (b, true)))) Φ (merge (Y.I j) s.2 z) := by
    intro z
    unfold NP accU
    congr 1; funext w
    rw [LinP.TP_acc hF s.1 j hd b]
  simp only [e1]
  rw [int_acc_mg hd b hT, mg_apply, ← int_sq_wick]
  congr 1; funext z
  simp only [hΦ]
  rw [← merge_sub_of_zero_off (vt_off_unt hd b), TP_resL hF, (wickS0 ι).transl, sub_eq_add_neg]

lemma sec_rejL {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) (z : ι → ℝ) :
    TP ρ B W (Function.update s.1 j (some (b, false))) (wick p)
        (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) =
      LawG.mg (Y.I j) (fun w => W j b w * wick (qPL ρ B W s p) w) z ∧
    TQ Y (Function.update s.1 j (some (b, false))) (wick p)
        (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) =
      LawG.mg (Y.I j) (wick (qQ Y s p)) z := by
  have hU : Unt Y (Function.update s.1 j (some (b, false))) ∪ Y.I j = Unt Y s.1 := by
    rw [unt_rej s.1 j hd b, union_comm]
  have hm : ∀ z1, merge (Y.I j) (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) z1 =
      merge (Unt Y s.1) s.2 (merge (Y.I j) z z1) := fun z1 => by rw [merge_merge, hU]
  constructor
  · rw [LinP.TP_rej hF s.1 j hd b (tame_wick p), mg_apply, mg_apply]
    congr 1; funext z1
    rw [hm, TP_resL hF]
    congr 1
    exact hF.dep j b _ _ fun a ha => by simp [merge, ha, I_sub_unt hd ha]
  · rw [TQ_rej s.1 j hd b (tame_wick p), mg_apply, mg_apply]
    congr 1; funext z1
    rw [hm, TQ_res]

lemma nrm2_sq {f : (ι → ℝ) → ℝ} : ∫ z, f z ^ 2 ∂(gaussian ι) = nrm (gaussian ι) 2 f ^ 2 := by
  rw [Chi.nrm2_eq, Num.n2, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma memLp_wick2 (q : MP ι) : MemLp (wick q) (ENNReal.ofReal 2) (gaussian ι) := by
  rw [Chi.two_eq]; exact (wickS0 ι).memLp q 2

lemma W_splitL (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (j : J) (b : U) (hg : B.g j b < 1)
    (y : ι → ℝ) :
    W j b y = (1 + B.g j b / (1 - B.g j b) * (1 - wl (B.vt ρ j b) y)) + (W j b y - W0 ρ B j b y) := by
  have h : (1 - B.g j b) ≠ 0 := by linarith
  unfold W0
  field_simp
  ring

lemma tame_W0L (ρ : ℝ) (B : Acts Y U) (j : J) (b : U) : Tame (W0 ρ B j b) := by
  unfold W0
  exact ((Tame.const 1).sub ((tame_wl _).const_mul _)).div_const _

lemma dep_W0L (ρ : ℝ) (B : Acts Y U) (j : J) (b : U) : Reads (Y.I j) (W0 ρ B j b) := by
  intro y y' h
  unfold W0
  rw [dep_wl (T := Y.I j) (u := B.vt ρ j b) (fun i hi => vt_supp B ρ j b hi) y y' h]

theorem E2L_rej {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) (hg0 : 0 ≤ B.g j b) (hg1 : B.g j b < 1) {ψ1 : ℝ} (hψ0 : 0 ≤ ψ1)
    (hψ : ∫ y, (W j b y - W0 ρ B j b y) ^ 2 ∂(gaussian ι) ≤ ψ1 ^ 2)
    (hev : EvI (Y.I j) (qPL ρ B W s p)) :
    E2L ρ B W p (rejU s j b) ≤
      (nn (qPL ρ B W s p - qQ Y s p) +
        B.g j b / (1 - B.g j b) * nn (Chi.sd (B.vt ρ j b) (qPL ρ B W s p)) +
          ψ1 * nn (qPL ρ B W s p)) ^ 2 := by
  set q := qPL ρ B W s p
  set q0 := qQ Y s p
  set gm := B.g j b / (1 - B.g j b)
  set v := B.vt ρ j b
  set I := Y.I j
  set ψt : (ι → ℝ) → ℝ := fun y => W j b y - W0 ρ B j b y
  have hgm : 0 ≤ gm := div_nonneg hg0 (by linarith)
  have hψT : Tame ψt := (hF.tame j b).sub (tame_W0L ρ B j b)
  have hW0T : Tame fun z => 1 + gm * (1 - wl v z) :=
    (Tame.const 1).add (((Tame.const 1).sub (tame_wl v)).const_mul gm)
  have e0 : E2L ρ B W p (rejU s j b) = ∫ z, (LawG.mg I (fun w => W j b w * wick q w) z -
      LawG.mg I (wick q0) z) ^ 2 ∂(gaussian ι) := by
    unfold E2L rejU
    rw [mg_apply]
    congr 1; funext z
    obtain ⟨h1, h2⟩ := sec_rejL hF p s hd b z
    rw [h1, h2]
  have e1 : ∀ z, LawG.mg I (fun w => W j b w * wick q w) z =
      LawG.mg I (fun w => (1 + gm * (1 - wl v w)) * wick q w) z + LawG.mg I (fun w => ψt w * wick q w) z := by
    intro z
    rw [← mg_add (hW0T.mul (tame_wick q)) (hψT.mul (tame_wick q))]
    congr 1; funext w
    rw [W_splitL ρ B W j b hg1]; ring
  have hsupp : Chi.Supp I {j} Y.I (fun _ => v) :=
    ⟨fun j' hj' => by rw [Finset.mem_singleton.1 hj'], fun j' hj' a ha => by
      rw [Finset.mem_singleton.1 hj'] at ha; exact vt_supp B ρ j b ha,
      fun j₁ h₁ j₂ h₂ hne => absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) hne⟩
  have hfe : Chi.FEven I (wick q) := by
    intro x
    rw [Wick.wick_eq, Wick.wick_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    unfold Wick.wv
    have : ∀ i, He' (m i) (Graupel.Rejection.Abstract.flip (Chi.fI I) x i) = (if i ∈ I then (-1 : ℝ) ^ m i else 1) * He' (m i) (x i) := by
      intro i
      rw [Chi.flip_fI_apply]
      split_ifs with hi
      · rw [herm_parity]
      · ring
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      univ_inter, Finset.prod_pow_eq_pow_sum, (hev m hm).neg_one_pow, one_mul]
  have hae := Chi.step_ae (wickS0 ι) hsupp (Finset.mem_singleton_self j) (Finset.empty_subset _)
    (Finset.notMem_empty j) gm hfe
  simp only [Chi.Wf, Finset.prod_empty, one_mul] at hae
  set F1 : (ι → ℝ) → ℝ := LawG.mg I (wick (q - gm • Chi.sd v q - q0)) with hF1
  set F2 : (ι → ℝ) → ℝ := LawG.mg I (fun w => ψt w * wick q w) with hF2
  have e2 : ∫ z, (LawG.mg I (fun w => W j b w * wick q w) z - LawG.mg I (wick q0) z) ^ 2 ∂(gaussian ι) =
      ∫ z, (F1 z + F2 z) ^ 2 ∂(gaussian ι) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    have hz2 : LawG.mg I (fun w => (1 + gm * (1 - wl v w)) * wick q w) z =
        LawG.mg I (wick (q - gm • Chi.sd v q)) z := by rw [hz]
    have h3 : LawG.mg I (wick (q - gm • Chi.sd v q - q0)) z =
        LawG.mg I (wick (q - gm • Chi.sd v q)) z - LawG.mg I (wick q0) z := by
      rw [← mg_sub (tame_wick _) (tame_wick _)]
      congr 1; funext w; rw [(wickS0 ι).sub]
    rw [e1, hz2, hF1, h3]
    ring
  have m1 := mg_le I (p := 2) (by norm_num) ((wickS0 ι).cont (q - gm • Chi.sd v q - q0)).measurable
    (memLp_wick2 _)
  have m2 := mg_mul_le I (p := 2) le_rfl (W := ψt) (G := wick q)
    (fun y y' h => by
      simp only [ψt]
      rw [hF.dep j b y y' h, dep_W0L ρ B j b y y' h]) hψT.meas hψT.memLp_two
    ((wickS0 ι).cont q).measurable (memLp_wick2 q)
  have hmin := nrm_add_le (μ := gaussian ι) (p := 2) (by norm_num) m1.2.1 m2.2.1
  have hψn : nrm (gaussian ι) 2 ψt ≤ ψ1 := by
    rw [Chi.nrm2_eq, Num.n2]; exact Real.sqrt_le_iff.2 ⟨hψ0, hψ⟩
  have hq1 : nrm (gaussian ι) 2 (wick (q - gm • Chi.sd v q - q0)) ≤ nn (q - q0) + gm * nn (Chi.sd v q) := by
    rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
    have : q - gm • Chi.sd v q - q0 = (q - q0) + (-gm) • Chi.sd v q := by
      rw [neg_smul]; abel
    rw [this]
    refine (nn_add alg _ _).trans ?_
    rw [nn_smul alg, abs_neg, abs_of_nonneg hgm]
  have hq2 : nrm (gaussian ι) 2 (wick q) = nn q := by rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
  rw [e0, e2, nrm2_sq]
  have hb : nrm (gaussian ι) 2 (fun z => F1 z + F2 z) ≤
      nn (q - q0) + gm * nn (Chi.sd v q) + ψ1 * nn q := by
    refine hmin.trans ?_
    have a1 := m1.2.2.trans hq1
    have a2 := m2.2.2.trans (mul_le_mul hψn hq2.le (LawG.nrm_nonneg _ _) hψ0)
    linarith
  have h0 : 0 ≤ nrm (gaussian ι) 2 (fun z => F1 z + F2 z) := LawG.nrm_nonneg _ _
  nlinarith

theorem NPL_rej {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι) (s : St ι J U) {j : J} (hd : s.1 j = none)
    (b : U) {ω1 : ℝ} (hω0 : 0 ≤ ω1) (hω : ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2) :
    NP ρ B W 1 (wick p) (rejU s j b) ≤ ω1 ^ 2 * fis (qPL ρ B W s p) (qPL ρ B W s p) := by
  set q := qPL ρ B W s p
  have e0 : NP ρ B W 1 (wick p) (rejU s j b) =
      ∫ z, (LawG.mg (Y.I j) (fun w => W j b w * wick q w) z) ^ 2 ∂(gaussian ι) := by
    unfold NP rejU
    rw [mg_apply]
    congr 1; funext z
    rw [(sec_rejL hF p s hd b z).1]
  have hWT := hF.tame j b
  have m2 := mg_mul_le (Y.I j) (p := 2) le_rfl (W := W j b) (G := wick q)
    (hF.dep j b) hWT.meas hWT.memLp_two ((wickS0 ι).cont q).measurable (memLp_wick2 q)
  have hWn : nrm (gaussian ι) 2 (W j b) ≤ ω1 := by
    rw [Chi.nrm2_eq, Num.n2]; exact Real.sqrt_le_iff.2 ⟨hω0, hω⟩
  have hq2 : nrm (gaussian ι) 2 (wick q) = nn q := by rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
  rw [e0, nrm2_sq, ← nn_sq alg]
  have hb := m2.2.2.trans (mul_le_mul hWn hq2.le (LawG.nrm_nonneg _ _) hω0)
  have h0 := LawG.nrm_nonneg (μ := gaussian ι) 2 (LawG.mg (Y.I j) fun w => W j b w * wick q w)
  calc nrm (gaussian ι) 2 (LawG.mg (Y.I j) fun w => W j b w * wick q w) ^ 2 ≤ (ω1 * nn q) ^ 2 :=
        pow_le_pow_left₀ h0 hb 2
    _ = ω1 ^ 2 * nn q ^ 2 := by ring

end Mldsa.LawG.Lb.LXiP
