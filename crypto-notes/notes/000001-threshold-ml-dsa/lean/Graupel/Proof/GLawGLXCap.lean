import Graupel.Proof.GLawGLXPot
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb.XL
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame Test Unt RejC QQ NQ ell aI nI StepC NormC NormOK zOf Good)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def pA (A : Tests Y V Λ Ξ) : J → V × Λ → Ξ → ℝ := fun j b ξ => A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2
noncomputable def pR (A : Tests Y V Λ Ξ) : J → V × Λ → Ξ → ℝ := fun j b ξ => A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2

open Classical in
noncomputable def Bad (S : Source Ξ ι) (ρ cap : ℝ) (A : Tests Y V Λ Ξ) (s : St ι J (V × Λ)) : ℝ :=
  EX S fun ξ => lik S ρ A (pA A) (pR A) s ξ * (if Good ρ cap A.act s.1 (S.x ξ) then 0 else 1)

section C

variable {S : Source Ξ ι} {ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ} {A : Tests Y V Λ Ξ}
  {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt)
include C

lemma lik_p_nn (s : St ι J (V × Λ)) (ξ : Ξ) : 0 ≤ lik S ρ A (pA A) (pR A) s ξ := by
  rw [lik_fac]
  refine prod_nonneg fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩
  · simp [fac]
  · exact div_nonneg (div_nonneg (C.D.pr_nonneg j b.1 b.2 ξ) (C.D.P0_pos j b.1 b.2).le)
      (by linarith [C.hg1' j b.1 b.2])
  · exact mul_nonneg (div_nonneg (div_nonneg (C.D.pa_nonneg j b.1 b.2 ξ) (C.D.P0_pos j b.1 b.2).le)
      (C.hg0' j b.1 b.2).le) (C.hn j b s.2 _).le

lemma lik_good (s : St ι J (V × Λ)) (ξ : Ξ) (hgd : Good ρ cap A.act s.1 (S.x ξ)) :
    lik S ρ A (pA A) (pR A) s ξ ≤ lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
      (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s ξ := by
  rw [lik_fac, lik_fac]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · rcases s.1 j with _ | ⟨b, _ | _⟩
    · simp [fac]
    · exact div_nonneg (div_nonneg (C.D.pr_nonneg j b.1 b.2 ξ) (C.D.P0_pos j b.1 b.2).le)
        (by linarith [C.hg1' j b.1 b.2])
    · exact mul_nonneg (div_nonneg (div_nonneg (C.D.pa_nonneg j b.1 b.2 ξ) (C.D.P0_pos j b.1 b.2).le)
        (C.hg0' j b.1 b.2).le) (C.hn j b s.2 _).le
  · rcases h : s.1 j with _ | ⟨b, _ | _⟩
    · simp [fac]
    · have hc := hgd j b false h
      have hp := C.D.P0_pos j b.1 b.2
      have : 0 < 1 - A.g j b.1 b.2 := by linarith [C.hg1' j b.1 b.2]
      simp only [fac, pR]
      refine div_le_div_of_nonneg_right ?_ this.le
      rw [div_le_iff₀ hp, mul_comm]
      exact C.D.dom_r j b.1 b.2 ξ hc
    · have hc := hgd j b true h
      have hp := C.D.P0_pos j b.1 b.2
      simp only [fac, pA]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (C.hg0' j b.1 b.2).le)
        (C.hn j b s.2 _).le
      rw [div_le_iff₀ hp, mul_comm]
      exact C.D.dom_a j b.1 b.2 ξ hc

lemma bad_eq (s : St ι J (V × Λ)) : Rp S ρ A s - Rg S ρ cap A s = Bad S ρ cap A s := by
  classical
  unfold Rp Dens Rg Bad EX
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  by_cases h : Good ρ cap A.act s.1 (S.x ξ)
  · simp only [if_pos h, mul_zero, sub_self]
  · simp only [if_neg h, mul_one, mul_zero, sub_zero]; rfl

lemma Rg_meas (d : Dst J (V × Λ)) : Measurable fun y => Rg S ρ cap A (d, y) := by
  classical
  unfold Rg
  refine Finset.measurable_sum _ fun ξ _ => Measurable.const_mul ?_ _
  by_cases h : Good ρ cap A.act d (S.x ξ)
  · simp only [if_pos h]; exact C.lik_meas _ _ d ξ
  · simp only [if_neg h]; exact measurable_const

lemma Rg_le (s : St ι J (V × Λ)) :
    0 ≤ Rg S ρ cap A s ∧ Rg S ρ cap A s ≤ RR S ρ A W e e' s ∧ Rg S ρ cap A s ≤ Rp S ρ A s := by
  classical
  refine ⟨sum_nonneg fun ξ _ => mul_nonneg (S.w_nonneg ξ) ?_, sum_le_sum fun ξ _ =>
    mul_le_mul_of_nonneg_left ?_ (S.w_nonneg ξ), sum_le_sum fun ξ _ =>
    mul_le_mul_of_nonneg_left ?_ (S.w_nonneg ξ)⟩
  · split_ifs
    · exact C.lik_p_nn s ξ
    · exact le_rfl
  · split_ifs with h
    · exact C.lik_good s ξ h
    · exact C.lik_r_nn s ξ
  · split_ifs
    · exact le_rfl
    · exact C.lik_p_nn s ξ

set_option maxHeartbeats 1000000 in
theorem potCap :
    Pot A (fun s => Rp S ρ A s - Rg S ρ cap A s)
      (Fintype.card J * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt))) := by
  classical
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tt C.tt_pos
  obtain ⟨liftS, liftP, pAdd, pSmul, pUsed, qC, qAdd, qScale, qMono, pInc⟩ :=
    C.hP Y A (fun j a l => (C.hg0' j a l).le) (fun j a l => (C.hg1' j a l).le)
      (fun j a l => (C.D.P0_pos j a l).le) C.D.P0_sum
  have hAd := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hη0 := C.η_nn
  have hμ0 := C.μ_nn
  set T := ∑ π, tt π with hT
  have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tt_pos π).le
  set Λ' : St ι J (V × Λ) → ℝ := fun s => (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ s) with hΛd
  have hΛ : Sup A Λ' := by
    have h1 : Sup A fun _ : St ι J (V × Λ) => c.m1t * (1 + μ + T) := liftS 1 _ (hAd.1 _)
    exact pSmul 1 _ (1 + η) (by linarith) (pAdd 1 _ _ h1 (pSmul 1 ΛZ c.m2t C.m2t hZs))
  have hΛn : ∀ s, 0 ≤ Λ' s := fun s => by
    simp only [hΛd]; have := hZn s; have := C.m1t; have := C.m2t; positivity
  set I' : St ι J (V × Λ) → J → V → Ξ → ℝ := fun s j a ξ =>
    if Good ρ cap A.act s.1 (S.x ξ) ∧ |A.theta ρ j a (S.x ξ)| ≤ cap then 0 else 1 with hI'
  have hgd : ∀ (s : St ι J (V × Λ)) (j : J) (a : V) (l : Λ) (acc : Bool), s.1 j = none → ∀ ξ,
      (if Good ρ cap A.act (Function.update s.1 j (some ((a, l), acc))) (S.x ξ) then (0 : ℝ) else 1) =
        I' s j a ξ := fun s j a l acc hs ξ => by
    simp only [hI', Ad.XL.good_update s.1 j hs (a, l) acc (S.x ξ)]
    rfl
  have hacc : ∀ s j a l, s.1 j = none → ∀ z, Bad S ρ cap A (accU Y s j (a, l) z) =
      EX S (fun ξ => lik S ρ A (pA A) (pR A) (accU Y s j (a, l) z) ξ * I' s j a ξ) :=
    fun s j a l hs z => EX_congr S fun ξ => by rw [← hgd s j a l true hs ξ]; rfl
  have hrej : ∀ s j a l, s.1 j = none → Bad S ρ cap A (rejU s j (a, l)) =
      EX S (fun ξ => lik S ρ A (pA A) (pR A) (rejU s j (a, l)) ξ * I' s j a ξ) :=
    fun s j a l hs => EX_congr S fun ξ => by rw [← hgd s j a l false hs ξ]; rfl
  have hXm : ∀ d, Measurable fun y => Bad S ρ cap A (d, y) := fun d => by
    unfold Bad
    exact EX_meas S fun ξ =>
      (C.lik_meas (pA A) (pR A) d ξ).mul_const (if Good ρ cap A.act d (S.x ξ) then (0 : ℝ) else 1)
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => Bad S ρ cap A (accU Y s j b z)) (gaussian ι) := by
    intro s j b hs
    obtain ⟨a, l⟩ := b
    simp_rw [hacc s j a l hs]
    exact (C.estep_core (pA A) (pR A) s j (a, l) hs (I' s j a) (fun _ => 0)).1
  have hstep : ∀ s j a, s.1 j = none → EstepL A (Bad S ρ cap A) s j a ≤ Bad S ρ cap A s + Λ' s := by
    intro s j a hs
    have core := C.estepL_core (pA A) (pR A) s j a hs (fun _ => I' s j a) (fun _ => I' s j a)
      (Bad S ρ cap A) (fun l z => hacc s j a l hs z) (fun l => hrej s j a l hs)
    rw [core]
    have hsum : ∀ ξ, ∑ l, A.P0 j a l * (pA A j (a, l) ξ * I' s j a ξ + pR A j (a, l) ξ * I' s j a ξ) =
        I' s j a ξ := fun ξ => by
      have : ∀ l, A.P0 j a l * (pA A j (a, l) ξ * I' s j a ξ + pR A j (a, l) ξ * I' s j a ξ) =
          (A.pa j a l ξ + A.pr j a l ξ) * I' s j a ξ := fun l => by
        have := (C.D.P0_pos j a l).ne'
        simp only [pA, pR]
        field_simp
      simp_rw [this]
      rw [← sum_mul, C.D.total j a ξ, one_mul]
    simp_rw [hsum]
    obtain ⟨Φ, hΦ, hΦx⟩ := C.D.cap j a
    have hsm : ∀ x, 0 ≤ smooth ρ Φ x := C.sm_nn hΦ.nonneg
    have h1 : EX S (fun ξ => lik S ρ A (pA A) (pR A) s ξ * I' s j a ξ) ≤
        EX S (fun ξ => lik S ρ A (pA A) (pR A) s ξ * (if Good ρ cap A.act s.1 (S.x ξ) then 0 else 1) +
          (1 + η) * (lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
            (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ))) := by
      refine EX_mono S fun ξ => ?_
      have hp := C.lik_p_nn s ξ
      have hi := C.lik_i_pos s ξ
      have hnn : 0 ≤ (1 + η) * (lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
          (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ)) :=
        mul_nonneg (by linarith) (mul_nonneg hi.le (hsm _))
      simp only [hI']
      by_cases hg : Good ρ cap A.act s.1 (S.x ξ)
      · by_cases hc : |A.theta ρ j a (S.x ξ)| ≤ cap
        · simp only [hg, hc, and_self, if_true, mul_zero]
          linarith
        · simp only [hg, hc, and_false, if_false, if_true, mul_one, mul_zero, zero_add]
          have hlt : cap < |A.theta ρ j a (S.x ξ)| := not_le.1 hc
          have h2 := hΦx (S.x ξ)
          rw [if_pos hlt] at h2
          have h3 := C.lik_good s ξ hg
          have h4 := (C.lik_bounds s ξ).2
          have h5 : lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ ≤
              lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ *
                smooth ρ Φ (S.x ξ) := le_mul_of_one_le_right hi.le h2
          nlinarith
      · simp only [hg, false_and, if_false, mul_one]
        linarith
    rw [EX_add, EX_mul] at h1
    have hpair := C.pair_le s j hs hΦ tt C.tt_pos
    have hEW := C.EW_hi s.1
    have hZ := hZd s
    have q : EX S (fun ξ => lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ)) ≤
        c.m1t * (1 + μ + T) + c.m2t * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2t
      have := mul_le_mul_of_nonneg_left (show EWd W s.1 + T ≤ 1 + μ + T by linarith) C.m1t
      linarith
    have eB : Bad S ρ cap A s = EX S (fun ξ => lik S ρ A (pA A) (pR A) s ξ *
        (if Good ρ cap A.act s.1 (S.x ξ) then 0 else 1)) := rfl
    have eL : Λ' s = (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ s) := rfl
    rw [eB, eL]
    have := mul_le_mul_of_nonneg_left q (by linarith : (0 : ℝ) ≤ 1 + η)
    linarith
  have hInc := pInc (Bad S ρ cap A) Λ' hXm hXi hΛ hΛn hstep
  have hB0 : ∀ s, 0 ≤ Bad S ρ cap A s := fun s => EX_nonneg S fun ξ =>
    mul_nonneg (C.lik_p_nn s ξ) (by split_ifs <;> norm_num)
  refine ⟨fun s => Bad S ρ cap A s + nfree s.1 * Λ' s, hInc, fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (hB0 s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    show Rp S ρ A s - Rg S ρ cap A s ≤ Bad S ρ cap A s + nfree s.1 * Λ' s
    rw [C.bad_eq s]
    linarith
  · have hB : Bad S ρ cap A (init ι J (V × Λ)) = 0 := by
      unfold Bad
      rw [EX_congr S (g := fun _ => (0 : ℝ)) fun ξ => by simp [Ad.XL.good_init (S.x ξ)]]
      exact EX_const S 0
    have hn0 := (hAd.2.2.2.2.2.2.2.2.2.2.2).1
    simp only [hB, hn0, zero_add]
    have eL : Λ' (init ι J (V × Λ)) = (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ (init ι J (V × Λ))) := rfl
    rw [eL]
    have h1 := mul_le_mul_of_nonneg_left hZi C.m2t
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (c.m1t * (1 + μ + T)))
      (by linarith : (0 : ℝ) ≤ 1 + η)
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h2 hn
    linarith

end Ctx

end C

end Mldsa.LawG.Lb.XL
