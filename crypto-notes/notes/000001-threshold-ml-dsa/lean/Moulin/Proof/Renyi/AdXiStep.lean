import Moulin.Proof.Renyi.AdXiRes
import Moulin.Proof.Renyi.AsmChiMarg
import Moulin.Proof.Renyi.AsmChiPeel

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def E2 (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (fun w => (TP ρ Smax gb A s.1 (wick p) w - TQ Y s.1 (wick p) w) ^ 2) s.2

lemma mg_apply (T : Finset ι) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    mg T f y = ∫ z, f (merge T y z) ∂(γ ι) := rfl

lemma int_sq_wick (q : MP ι) : ∫ z, wick q z ^ 2 ∂(γ ι) = fis q q := by
  rw [← (wickS0 ι).inner]; congr 1; funext z; ring

theorem E2_eq (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) :
    E2 ρ Smax gb A p s = fis (qP ρ Smax gb A s p - qQ Y s p) (qP ρ Smax gb A s p - qQ Y s p) := by
  unfold E2
  rw [mg_apply, ← int_sq_wick]
  congr 1; funext z
  rw [TP_res, TQ_res, (wickS0 ι).sub]

theorem NP_eq (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) :
    NP ρ Smax gb A 1 (wick p) s = fis (qP ρ Smax gb A s p) (qP ρ Smax gb A s p) := by
  unfold NP
  rw [mg_apply, ← int_sq_wick]
  congr 1; funext z
  rw [TP_res]

lemma vt_off_unt {ρ : ℝ} {A : Acts Y V} {d : Dst J V} {j : J} (hd : d j = none) (b : V) :
    ∀ i, i ∉ Unt Y d → A.vt ρ j b i = 0 := fun i hi =>
  vt_supp A ρ j b fun h => hi (I_sub_unt hd h)

lemma tame_E2f (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (d : Dst J V) :
    Tame fun w => (TP ρ Smax gb A d (wick p) w - TQ Y d (wick p) w) ^ 2 :=
  ((tame_TP ρ Smax gb A d (tame_wick p)).sub (tame_TQ d (tame_wick p))).pow 2

lemma int_acc_mg {d : Dst J V} {j : J} (hd : d j = none) (b : V) {Φ : (ι → ℝ) → ℝ} (hΦ : Tame Φ)
    (y : ι → ℝ) :
    ∫ z, mg (Unt Y (Function.update d j (some (b, true)))) Φ (merge (Y.I j) y z) ∂(γ ι) =
      mg (Unt Y d) Φ y := by
  rw [← mg_apply, mg_mg _ _ hΦ, ← unt_acc d j hd b]

theorem E2_acc (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) :
    ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) =
      fis (transl (-A.vt ρ j b) (qP ρ Smax gb A s p) - qQ Y s p)
        (transl (-A.vt ρ j b) (qP ρ Smax gb A s p) - qQ Y s p) := by
  set Φ : (ι → ℝ) → ℝ := fun w =>
    (TP ρ Smax gb A s.1 (wick p) (w - A.vt ρ j b) - TQ Y s.1 (wick p) w) ^ 2 with hΦ
  have hT : Tame Φ := (((tame_TP ρ Smax gb A s.1 (tame_wick p)).comp_sub _).sub
    (tame_TQ s.1 (tame_wick p))).pow 2
  have e1 : ∀ z, E2 ρ Smax gb A p (accU Y s j b z) =
      mg (Unt Y (Function.update s.1 j (some (b, true)))) Φ (merge (Y.I j) s.2 z) := by
    intro z
    unfold E2 accU
    congr 1; funext w
    rw [TP_acc ρ Smax gb A s.1 j hd b, TQ_acc s.1 j hd b]
  simp only [e1]
  rw [int_acc_mg hd b hT, mg_apply, ← int_sq_wick]
  congr 1; funext z
  simp only [hΦ]
  rw [← merge_sub_of_zero_off (vt_off_unt hd b), TP_res, TQ_res, (wickS0 ι).sub,
    (wickS0 ι).transl, ← sub_eq_add_neg]

theorem NP_acc (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) :
    ∫ z, NP ρ Smax gb A 1 (wick p) (accU Y s j b z) ∂(γ ι) =
      fis (transl (-A.vt ρ j b) (qP ρ Smax gb A s p)) (transl (-A.vt ρ j b) (qP ρ Smax gb A s p)) := by
  set Φ : (ι → ℝ) → ℝ := fun w => TP ρ Smax gb A s.1 (wick p) (w - A.vt ρ j b) ^ (2 * 1) with hΦ
  have hT : Tame Φ := ((tame_TP ρ Smax gb A s.1 (tame_wick p)).comp_sub _).pow _
  have e1 : ∀ z, NP ρ Smax gb A 1 (wick p) (accU Y s j b z) =
      mg (Unt Y (Function.update s.1 j (some (b, true)))) Φ (merge (Y.I j) s.2 z) := by
    intro z
    unfold NP accU
    congr 1; funext w
    rw [TP_acc ρ Smax gb A s.1 j hd b]
  simp only [e1]
  rw [int_acc_mg hd b hT, mg_apply, ← int_sq_wick]
  congr 1; funext z
  simp only [hΦ]
  rw [← merge_sub_of_zero_off (vt_off_unt hd b), TP_res, (wickS0 ι).transl, sub_eq_add_neg]

lemma sec_rej (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) (z : ι → ℝ) :
    TP ρ Smax gb A (Function.update s.1 j (some (b, false))) (wick p)
        (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) =
      mg (Y.I j) (fun w => W1 ρ Smax gb A j b w * wick (qP ρ Smax gb A s p) w) z ∧
    TQ Y (Function.update s.1 j (some (b, false))) (wick p)
        (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) =
      mg (Y.I j) (wick (qQ Y s p)) z := by
  have hU : Unt Y (Function.update s.1 j (some (b, false))) ∪ Y.I j = Unt Y s.1 := by
    rw [unt_rej s.1 j hd b, union_comm]
  have hm : ∀ z1, merge (Y.I j) (merge (Unt Y (Function.update s.1 j (some (b, false)))) s.2 z) z1 =
      merge (Unt Y s.1) s.2 (merge (Y.I j) z z1) := fun z1 => by rw [merge_merge, hU]
  constructor
  · rw [TP_rej ρ Smax gb A s.1 j hd b (tame_wick p), mg_apply, mg_apply]
    congr 1; funext z1
    rw [hm, TP_res]
    congr 1
    exact dep_W1 ρ Smax gb A j b _ _ fun a ha => by simp [merge, ha, I_sub_unt hd ha]
  · rw [TQ_rej s.1 j hd b (tame_wick p), mg_apply, mg_apply]
    congr 1; funext z1
    rw [hm, TQ_res]

lemma nrm2_sq {f : (ι → ℝ) → ℝ} : ∫ z, f z ^ 2 ∂(γ ι) = nrm (γ ι) 2 f ^ 2 := by
  rw [Chi.nrm2_eq, Num.n2, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma memLp_wick2 (q : MP ι) : MemLp (wick q) (ENNReal.ofReal 2) (γ ι) := by
  rw [Chi.two_eq]; exact (wickS0 ι).memLp q 2

lemma W1_split (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (b : V) (hg : A.g j b < 1) (y : ι → ℝ) :
    W1 ρ Smax gb A j b y = (1 + A.g j b / (1 - A.g j b) * (1 - wl (A.vt ρ j b) y)) +
      gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b) := by
  have h : (1 - A.g j b) ≠ 0 := by linarith
  unfold W1 ut1
  field_simp
  ring

theorem E2_rej (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) (hg0 : 0 ≤ A.g j b) (hg1 : A.g j b < 1) {ψ1 : ℝ} (hψ0 : 0 ≤ ψ1)
    (hψ : ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2)
    (hev : EvI (Y.I j) (qP ρ Smax gb A s p)) :
    E2 ρ Smax gb A p (rejU s j b) ≤
      (nn (qP ρ Smax gb A s p - qQ Y s p) +
        A.g j b / (1 - A.g j b) * nn (Chi.sd (A.vt ρ j b) (qP ρ Smax gb A s p)) +
          ψ1 * nn (qP ρ Smax gb A s p)) ^ 2 := by
  set q := qP ρ Smax gb A s p
  set q0 := qQ Y s p
  set gm := A.g j b / (1 - A.g j b)
  set v := A.vt ρ j b
  set I := Y.I j
  set ψt : (ι → ℝ) → ℝ := fun y => gb * psi1 Smax v y / (1 - A.g j b)
  have hgm : 0 ≤ gm := div_nonneg hg0 (by linarith)
  have hψT : Tame ψt := ((tame_psi1 Smax v).const_mul gb).div_const _
  have hW0T : Tame fun z => 1 + gm * (1 - wl v z) :=
    (Tame.const 1).add (((Tame.const 1).sub (tame_wl v)).const_mul gm)
  have e0 : E2 ρ Smax gb A p (rejU s j b) = ∫ z, (mg I (fun w => W1 ρ Smax gb A j b w * wick q w) z -
      mg I (wick q0) z) ^ 2 ∂(γ ι) := by
    unfold E2 rejU
    rw [mg_apply]
    congr 1; funext z
    obtain ⟨h1, h2⟩ := sec_rej ρ Smax gb A p s hd b z
    rw [h1, h2]
  have e1 : ∀ z, mg I (fun w => W1 ρ Smax gb A j b w * wick q w) z =
      mg I (fun w => (1 + gm * (1 - wl v w)) * wick q w) z + mg I (fun w => ψt w * wick q w) z := by
    intro z
    rw [← mg_add (hW0T.mul (tame_wick q)) (hψT.mul (tame_wick q))]
    congr 1; funext w
    rw [W1_split ρ Smax gb A j b hg1]; ring
  have hsupp : Chi.Supp I {j} Y.I (fun _ => v) :=
    ⟨fun j' hj' => by rw [Finset.mem_singleton.1 hj'], fun j' hj' a ha => by
      rw [Finset.mem_singleton.1 hj'] at ha; exact vt_supp A ρ j b ha,
      fun j₁ h₁ j₂ h₂ hne => absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) hne⟩
  have hfe : Chi.FEven I (wick q) := by
    intro x
    rw [Wick.wick_eq, Wick.wick_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    unfold Wick.wv
    have : ∀ i, He (m i) (flip (Chi.fI I) x i) = (if i ∈ I then (-1 : ℝ) ^ m i else 1) * He (m i) (x i) := by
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
  set F1 : (ι → ℝ) → ℝ := mg I (wick (q - gm • Chi.sd v q - q0)) with hF1
  set F2 : (ι → ℝ) → ℝ := mg I (fun w => ψt w * wick q w) with hF2
  have e2 : ∫ z, (mg I (fun w => W1 ρ Smax gb A j b w * wick q w) z - mg I (wick q0) z) ^ 2 ∂(γ ι) =
      ∫ z, (F1 z + F2 z) ^ 2 ∂(γ ι) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    have hz2 : mg I (fun w => (1 + gm * (1 - wl v w)) * wick q w) z =
        mg I (wick (q - gm • Chi.sd v q)) z := by rw [hz]
    have h3 : mg I (wick (q - gm • Chi.sd v q - q0)) z =
        mg I (wick (q - gm • Chi.sd v q)) z - mg I (wick q0) z := by
      rw [← mg_sub (tame_wick _) (tame_wick _)]
      congr 1; funext w; rw [(wickS0 ι).sub]
    rw [e1, hz2, hF1, h3]
    ring
  have m1 := mg_le I (p := 2) (by norm_num) ((wickS0 ι).cont (q - gm • Chi.sd v q - q0)).measurable
    (memLp_wick2 _)
  have m2 := mg_mul_le I (p := 2) le_rfl (W := ψt) (G := wick q)
    (fun y y' h => by
      have hw := dep_wl (T := I) (u := v) (fun i hi => vt_supp A ρ j b hi) y y' h
      simp only [ψt, psi1, hw]) hψT.meas hψT.memLp_two
    ((wickS0 ι).cont q).measurable (memLp_wick2 q)
  have hmin := nrm_add_le (μ := γ ι) (p := 2) (by norm_num) m1.2.1 m2.2.1
  have hψn : nrm (γ ι) 2 ψt ≤ ψ1 := by
    rw [Chi.nrm2_eq, Num.n2]; exact Real.sqrt_le_iff.2 ⟨hψ0, hψ⟩
  have hq1 : nrm (γ ι) 2 (wick (q - gm • Chi.sd v q - q0)) ≤ nn (q - q0) + gm * nn (Chi.sd v q) := by
    rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
    have : q - gm • Chi.sd v q - q0 = (q - q0) + (-gm) • Chi.sd v q := by
      rw [neg_smul]; abel
    rw [this]
    refine (nn_add alg _ _).trans ?_
    rw [nn_smul alg, abs_neg, abs_of_nonneg hgm]
  have hq2 : nrm (γ ι) 2 (wick q) = nn q := by rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
  rw [e0, e2, nrm2_sq]
  have hb : nrm (γ ι) 2 (fun z => F1 z + F2 z) ≤
      nn (q - q0) + gm * nn (Chi.sd v q) + ψ1 * nn q := by
    refine hmin.trans ?_
    have a1 := m1.2.2.trans hq1
    have a2 := m2.2.2.trans (mul_le_mul hψn hq2.le (nrm_nonneg _ _) hψ0)
    linarith
  have h0 : 0 ≤ nrm (γ ι) 2 (fun z => F1 z + F2 z) := nrm_nonneg _ _
  nlinarith

theorem NP_rej (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) {j : J} (hd : s.1 j = none)
    (b : V) {ω1 : ℝ} (hω0 : 0 ≤ ω1) (hω : ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) :
    NP ρ Smax gb A 1 (wick p) (rejU s j b) ≤ ω1 ^ 2 * fis (qP ρ Smax gb A s p) (qP ρ Smax gb A s p) := by
  set q := qP ρ Smax gb A s p
  have e0 : NP ρ Smax gb A 1 (wick p) (rejU s j b) =
      ∫ z, (mg (Y.I j) (fun w => W1 ρ Smax gb A j b w * wick q w) z) ^ 2 ∂(γ ι) := by
    unfold NP rejU
    rw [mg_apply]
    congr 1; funext z
    rw [(sec_rej ρ Smax gb A p s hd b z).1]
  have hWT := tame_W1 ρ Smax gb A j b
  have m2 := mg_mul_le (Y.I j) (p := 2) le_rfl (W := W1 ρ Smax gb A j b) (G := wick q)
    (dep_W1 ρ Smax gb A j b) hWT.meas hWT.memLp_two ((wickS0 ι).cont q).measurable (memLp_wick2 q)
  have hWn : nrm (γ ι) 2 (W1 ρ Smax gb A j b) ≤ ω1 := by
    rw [Chi.nrm2_eq, Num.n2]; exact Real.sqrt_le_iff.2 ⟨hω0, hω⟩
  have hq2 : nrm (γ ι) 2 (wick q) = nn q := by rw [Chi.nrm2_eq, Chi.n2_wick (wickS0 ι)]
  rw [e0, nrm2_sq, ← nn_sq alg]
  have hb := m2.2.2.trans (mul_le_mul hWn hq2.le (nrm_nonneg _ _) hω0)
  have h0 := nrm_nonneg (μ := γ ι) 2 (mg (Y.I j) fun w => W1 ρ Smax gb A j b w * wick q w)
  calc nrm (γ ι) 2 (mg (Y.I j) fun w => W1 ρ Smax gb A j b w * wick q w) ^ 2 ≤ (ω1 * nn q) ^ 2 :=
        pow_le_pow_left₀ h0 hb 2
    _ = ω1 ^ 2 * nn q ^ 2 := by ring

end Moulin.Proof.Renyi.Ad.XiP
