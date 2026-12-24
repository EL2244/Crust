import Rime.Proof.Lemmas.Hybrids.CLStep3
import Rime.Proof.Lemmas.Hybrids.CMThm1
open Finset Matrix
namespace Rime.Mldsa87.MaskedForm.Line
open Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball weight mem_ball)
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

theorem theta_step (cut : ℕ → ℤ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 256) (a : Array ℤ) (hcut : 0 ≤ cut (k - 2))
    (hu : uOf cut k a ≤ 8 * ONE) :
    psi ((uOf cut k a : ℝ) / 2 ^ 30) ≤ (scOf cut k a : ℝ) * (257 - k : ℕ) / 2 ^ 31 := by
  have hu0 := uOf_nonneg cut k (by omega) a hcut
  have hp := psiZ_ge hu0 hu
  have hp0 := psiZ_nonneg hu0
  refine hp.trans ?_
  set m : ℤ := 256 - k + 1 with hm
  have hmpos : (0 : ℤ) < m := by omega
  have hmR : ((257 - k : ℕ) : ℝ) = (m : ℝ) := by rw [hm]; push_cast [Nat.cast_sub (by omega : k ≤ 257)]; ring
  set q : ℤ := (2 : ℤ) ^ 40 / m with hq
  have hq1 : ((2 : ℝ) ^ 40) < ((q + 1 : ℤ) : ℝ) * m := by
    have := Int.lt_ediv_add_one_mul_self ((2 : ℤ) ^ 40) hmpos
    exact_mod_cast this
  have hsc : (2 * (psiZ (uOf cut k a) : ℝ) * ((q + 1 : ℤ) : ℝ)) / 2 ^ 40 < (scOf cut k a : ℝ) := by
    have := shr_add_one_gt (2 * psiZ (min (uOf cut k a) (8 * ONE)) * (q + 1)) 40
    rw [min_eq_left hu] at this
    unfold scOf; rw [min_eq_left hu]
    push_cast at this ⊢
    exact this
  rw [hmR]
  have hmR0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hpz : (0 : ℝ) ≤ (psiZ (uOf cut k a) : ℝ) := by exact_mod_cast hp0
  have key : (psiZ (uOf cut k a) : ℝ) * 2 ^ 40 ≤ (psiZ (uOf cut k a) : ℝ) * (((q + 1 : ℤ) : ℝ) * m) :=
    mul_le_mul_of_nonneg_left hq1.le hpz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hsc, key]

theorem step_ineq (cut : ℕ → ℤ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 256) (arr : Array ℤ)
    (hflag : (stepZ cut k arr).2.2 = true) (c : Fin 256 → ℤ) (hc : c ∈ ball (k - 1)) :
    Q (toR (2 ^ 30) arr) (cR c) + 2 * ((scOf cut k arr : ℝ) * (257 - k : ℕ) / 2 ^ 31) / (257 - k : ℕ) *
        ((nega (toR (2 ^ 30) arr) *ᵥ cR c) ⬝ᵥ (nega (toR (2 ^ 30) arr) *ᵥ cR c))
      ≤ Q (toR (2 ^ 30) (stepZ cut k arr).1) (cR c) + (((stepZ cut k arr).2.1 : ℝ) + (k - 1 : ℕ) ^ 2) / 2 ^ 30 := by
  have hfl := hflag
  simp only [stepZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hfl
  have hincr : (stepZ cut k arr).2.1 = (k - 1 : ℤ) * (shr (scOf cut k arr * square (eOf arr) 0) 60 + 1) := by
    rw [stepZ_eq]; rfl
  have hN : ∀ j : ℕ, ∀ hj : j < 128, (stepZ cut k arr).1.getD j 0 =
      if j = 0 then 0 else (eOf arr).getD j 0 + shr (scOf cut k arr * square (eOf arr) j) 60 := by
    intro j hj; rw [stepZ_eq, getD_ofFn _ j hj]
  have hae : toR (2 ^ 30) arr = toR (2 ^ 30) (eOf arr) := (toR_eOf hfl.1 _).symm
  rw [hincr, hae]
  generalize (stepZ cut k arr).1 = N at hN ⊢
  generalize scOf cut k arr = sc at hN ⊢
  generalize eOf arr = e at hN ⊢
  set s : ℝ := 2 ^ 30 with hs
  have hs0 : (0 : ℝ) < s := by positivity
  have hs2 : s ^ 2 = 2 ^ 60 := by rw [hs]; norm_num
  have hSA : SA (toR s e) := SA_toR s e
  generalize ha : toR s e = a at hSA ⊢
  have hm0 : ((257 - k : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((257 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 257 - k)
    exact this.ne'
  have hth : 2 * ((sc : ℝ) * (257 - k : ℕ) / 2 ^ 31) / (257 - k : ℕ) = (sc : ℝ) / s := by
    rw [hs]; field_simp
  rw [hth, sq_norm hSA]
  set sp : ℝ := (sc : ℝ) / s with hsp
  have h1 : Q a (cR c) + sp * Q (rmul a a) (cR c) =
      Q (toR s N) (cR c) + Q (a + sp • rmul a a - toR s N) (cR c) := by
    rw [← Q_smul, ← Q_add, ← Q_add]; congr 1; abel
  rw [h1, add_le_add_iff_left, corr_all]
  set d := a + sp • rmul a a - toR s N with hd
  have hdSA : SA d := SA_sub (SA_add hSA (SA_smul sp (SA_sq hSA))) (SA_toR s N)
  have hsq : ∀ m : Fin 256, rmul a a m = (square e m.1 : ℝ) / s ^ 2 := fun m => by
    rw [← ha]; exact square_eq s hs0.ne' e m
  have hd0 : d 0 = (sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90 := by
    have : a 0 = 0 := by rw [← ha]; exact toR_zero s e
    simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, toR_zero, this, hsp, hs2]
    simp only [Fin.val_zero]; rw [hs]; field_simp; ring
  have hlow : ∀ m : Fin 256, 1 ≤ m.1 → m.1 ≤ 127 → 0 ≤ d m ∧ d m < 1 / s := by
    intro m h1 h2
    have ham : a m = ((e.getD m.1 0 : ℤ) : ℝ) / s := by rw [← ha]; unfold toR; rw [if_pos ⟨h1, h2⟩]
    have hNm : toR s N m = (((e.getD m.1 0 + shr (sc * square e m.1) 60 : ℤ)) : ℝ) / s := by
      unfold toR; rw [if_pos ⟨h1, h2⟩, hN m.1 (by omega), if_neg (by omega)]
    have hdm : d m = ((sc * square e m.1 : ℤ) / 2 ^ 60 - (shr (sc * square e m.1) 60 : ℝ)) / s := by
      simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, ham, hNm, hsp, hs2]
      push_cast; field_simp; ring
    have l1 := shr_le (sc * square e m.1) 60
    have l2 := shr_add_one_gt (sc * square e m.1) 60
    rw [hdm]
    constructor
    · exact div_nonneg (by linarith) hs0.le
    · rw [div_lt_div_iff_of_pos_right hs0]; linarith
  have hdm : ∀ m : Fin 256, m ≠ 0 → |d m| ≤ 1 / s := by
    intro m hm
    have hm0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
    have hmv := m.2
    have hneg : (-m).1 = 256 - m.1 := by rw [Fin.val_neg']; omega
    rcases lt_trichotomy m.1 128 with hlt | heq | hgt
    · have := hlow m (by omega) (by omega); rw [abs_of_nonneg this.1]; exact this.2.le
    · have h := (SA_iff d).1 hdSA m hm
      have hmm : -m = m := Fin.ext (by rw [hneg]; omega)
      rw [hmm] at h
      have : d m = 0 := by linarith
      rw [this, abs_zero]; positivity
    · have h := (SA_iff d).1 hdSA m hm
      have hl := hlow (-m) (by omega) (by omega)
      rw [h] at hl
      rw [abs_of_nonpos (by linarith [hl.1])]; linarith [hl.2]
  have hrho0 : rmul (cR c) (conj (cR c)) 0 = (k - 1 : ℕ) := by rw [rho0, sum_sq_ball hc]
  have habs := sum_abs_rho (cR c)
  rw [sum_abs_cR hc] at habs
  rw [← Finset.add_sum_erase _ _ (mem_univ 0), hrho0, hd0]
  have hrest : ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m ≤ ((k - 1 : ℕ) : ℝ) ^ 2 / s := by
    calc ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m
        ≤ ∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m| * (1 / s) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdm m (Finset.mem_erase.1 hm).1) (abs_nonneg _)
      _ ≤ (∑ m, |rmul (cR c) (conj (cR c)) m|) * (1 / s) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => abs_nonneg _) (by positivity)
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ 2 / s := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right habs hs0.le
  have hd0le : (sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90 ≤ ((shr (sc * square e 0) 60 : ℤ) + 1 : ℝ) / s := by
    have := shr_add_one_gt (sc * square e 0) 60
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at this
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  have hk1 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
  have hcast : (((k : ℤ) - 1 : ℤ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  calc ((k - 1 : ℕ) : ℝ) * ((sc : ℝ) * (square e 0 : ℝ) / 2 ^ 90)
        + ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * d m
      ≤ ((k - 1 : ℕ) : ℝ) * (((shr (sc * square e 0) 60 : ℤ) + 1 : ℝ) / s) + ((k - 1 : ℕ) : ℝ) ^ 2 / s :=
        add_le_add (mul_le_mul_of_nonneg_left hd0le hk1) hrest
    _ = (((((k : ℤ) - 1) * (shr (sc * square e 0) 60 + 1) : ℤ) : ℝ) + ((k - 1 : ℕ) : ℝ) ^ 2) / s := by
        push_cast; rw [← hcast]; push_cast; ring

theorem thm1 {W : ℕ} (h1 : 1 ≤ W) (hW : W ≤ 256) (a : ℕ → Fin 256 → ℝ) (U θ β : ℕ → ℝ) (hsa : ∀ k, SA (a k)) (h0 : ∀ k, a k 0 = 0)
    (hU : ∀ k ∈ Icc 2 W, ∀ c ∈ ball (k - 1), ∀ j, c j = 0 → |2 * (nega (a k) *ᵥ cR c) j| ≤ U k)
    (hθ : ∀ k ∈ Icc 2 W, 0 ≤ U k ∧ psi (U k) ≤ θ k)
    (hstep : ∀ k ∈ Icc 2 W, ∀ c ∈ ball (k - 1),
      Q (a k) (cR c) + 2 * θ k / (257 - k : ℕ) * ((nega (a k) *ᵥ cR c) ⬝ᵥ (nega (a k) *ᵥ cR c))
        ≤ Q (a (k - 1)) (cR c) + β k) :
    avgB W (fun c => Real.exp (Q (a W) (cR c))) ≤ Real.exp (∑ k ∈ Icc 2 W, β k) := by
  have key : ∀ k, 1 ≤ k → k ≤ W →
      avgB k (fun c => Real.exp (Q (a k) (cR c))) ≤ Real.exp (∑ i ∈ Icc 2 k, β i) := by
    intro k hk1 hkW
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      ·
        rw [avg_grow 1 le_rfl (by norm_num)]
        have : ∀ c ∈ ball (1 - 1), (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
            Real.exp (Q (a (0 + 1)) (cR (c + Pi.single j e)))) / (2 * (257 - 1 : ℕ)) ≤ 1 := by
          intro c hc
          have hc0 := ball_zero hc
          subst hc0
          have hQ : ∀ j (e : ℤ), e ∈ ({-1, 1} : Finset ℤ) →
              Q (a (0 + 1)) (cR (0 + Pi.single j e)) = 0 := by
            intro j e he
            have hcr : cR (0 : Fin 256 → ℤ) = 0 := by funext i; simp [cR]
            rw [cR_add_single, hcr, Q_add_single (hsa _), h0]
            simp [Q]
          have hcard := card_unused (k := 1) le_rfl (by norm_num) hc
          rw [div_le_one (by norm_num)]
          calc (∑ j ∈ univ.filter (fun j => (0 : Fin 256 → ℤ) j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
                Real.exp (Q (a (0 + 1)) (cR (0 + Pi.single j e))))
              = ∑ j ∈ univ.filter (fun j => (0 : Fin 256 → ℤ) j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
                  (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
                rw [hQ j e he, Real.exp_zero]
            _ = 2 * (257 - 1 : ℕ) := by
                simp only [Finset.sum_const, Finset.card_pair (by norm_num : (-1 : ℤ) ≠ 1), hcard]
                norm_num
            _ ≤ _ := le_rfl
        refine (avgB_mono this).trans ?_
        rw [avgB_const (by norm_num)]
        simp
      · have hk2 : 2 ≤ k + 1 := by omega
        have hmem : k + 1 ∈ Icc 2 W := Finset.mem_Icc.2 ⟨hk2, hkW⟩
        have ih' := ih (by omega) (by omega)
        rw [avg_grow (k + 1) (by omega) (by omega)]
        have hpt : ∀ c ∈ ball (k + 1 - 1),
            (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
              Real.exp (Q (a (k + 1)) (cR (c + Pi.single j e)))) / (2 * (257 - (k + 1) : ℕ)) ≤
            Real.exp (β (k + 1)) * Real.exp (Q (a k) (cR c)) := by
          intro c hc
          refine (step_inner (hsa _) (h0 _) hk2 (by omega) hc (hU _ hmem c hc) (hθ _ hmem).2).trans ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := hstep _ hmem c hc
          simp only [Nat.add_sub_cancel] at this
          linarith
        refine (avgB_mono hpt).trans ?_
        rw [avgB_const_mul]
        simp only [Nat.add_sub_cancel]
        calc Real.exp (β (k + 1)) * avgB k (fun c => Real.exp (Q (a k) (cR c)))
            ≤ Real.exp (β (k + 1)) * Real.exp (∑ i ∈ Icc 2 k, β i) := by gcongr
          _ = Real.exp (∑ i ∈ Icc 2 (k + 1), β i) := by
              rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
              ring_nf
  exact key W h1 le_rfl

end Rime.Mldsa87.MaskedForm.Line
