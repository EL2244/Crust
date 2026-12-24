import Graupel.Proof.Rejection.AdIdealB
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.Ad

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace IdealP

noncomputable def Ψi (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) : (ι → ℝ) → ℝ :=
  fun w => match d j with
    | some (b, false) => W1 ρ Smax gb A j b w
    | _ => 1

lemma tame_Ψi (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) : Tame (Ψi ρ Smax gb A d j) := by
  unfold Ψi
  rcases d j with _ | ⟨b, _ | _⟩
  · exact tame_one
  · exact tame_W1 ρ Smax gb A j b
  · exact tame_one

lemma dep_Ψi (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (j : J) :
    Reads (Y.I j) (Ψi ρ Smax gb A d j) := by
  unfold Ψi
  rcases d j with _ | ⟨b, _ | _⟩
  · exact fun _ _ _ => rfl
  · exact dep_W1 ρ Smax gb A j b
  · exact fun _ _ _ => rfl

lemma sm_one (ρ : ℝ) (x : ι → ℝ) : smooth ρ (fun _ => (1 : ℝ)) x = 1 := by simp [smooth]

lemma Ψi_none {ρ Smax gb : ℝ} {A : Acts Y V} {d : Dst J V} {j : J} (h : d j = none) :
    Ψi ρ Smax gb A d j = fun _ => 1 := by
  funext w; unfold Ψi; rw [h]

lemma Ψi_rej {ρ Smax gb : ℝ} {A : Acts Y V} {d : Dst J V} {j : J} {b : V}
    (h : d j = some (b, false)) : Ψi ρ Smax gb A d j = W1 ρ Smax gb A j b := by
  funext w; unfold Ψi; rw [h]

lemma measurable_WD (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) :
    Measurable (WD ρ Smax gb A d) := by
  unfold WD
  refine Finset.measurable_prod _ fun j _ => ?_
  rcases d j with _ | ⟨b, _ | _⟩
  · exact measurable_const
  · exact (tame_W1 ρ Smax gb A j b).1
  · exact measurable_const

lemma lik_ideal {ρ : ℝ} (hρ : ρ ^ 2 < 1) (Smax gb : ℝ) (A : Acts Y V) (hg0 : ∀ j b, 0 < A.g j b)
    (_hg1 : ∀ j b, A.g j b < 1) (s : St ι J V) (x : ι → ℝ) :
    lik ρ A (aI ρ A) (bI ρ Smax gb A) s x = ∏ j, cf ρ A (Ψi ρ Smax gb A s.1) s.2 x j (s.1 j) := by
  rw [LikP.lik_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : s.1 j with _ | ⟨b, _ | _⟩
  · simp only [LikP.fac, cf, Ψi_none h, sm_one]
  · simp only [LikP.fac, cf, Ψi_rej h, bI, W1, smooth]
    rw [integral_div]
  · simp only [LikP.fac, cf, accF, aI, LikP.nI_eq hρ]
    have := (hg0 j b).ne'
    field_simp

lemma WD_eq (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (w : ι → ℝ) :
    ∏ j, pf (Ψi ρ Smax gb A d) w j (d j) = WD ρ Smax gb A d w := by
  unfold WD
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp [pf, Ψi, h]

lemma dens_ideal (S : Source Ξ ι) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (Smax gb : ℝ) (A : Acts Y V)
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (s : St ι J V) :
    Integrable (fun z => (fun w => WD ρ Smax gb A s.1 w * S.F ρ (w - uD ρ A s.1))
      (merge (AccC Y s.1)ᶜ s.2 z)) (gaussian ι) ∧
    Dens S ρ A (aI ρ A) (bI ρ Smax gb A) s =
      mg (AccC Y s.1)ᶜ (fun w => WD ρ Smax gb A s.1 w * S.F ρ (w - uD ρ A s.1)) s.2 := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have H := core S h0 h1 A s.1 (Ψi ρ Smax gb A s.1) (tame_Ψi ρ Smax gb A s.1)
    (dep_Ψi ρ Smax gb A s.1) s.2
  simp only [WD_eq] at H
  refine ⟨H.1, ?_⟩
  rw [Dens, ← H.2]
  exact Ex_congr S fun x => lik_ideal hρ Smax gb A hg0 hg1 s x

lemma lik_sim {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (hg0 : ∀ j b, 0 < A.g j b)
    (hg1 : ∀ j b, A.g j b < 1) (s : St ι J V) (x : ι → ℝ) :
    lik ρ A.sim A.sim.p (fun j a x => 1 - A.sim.p j a x) s x =
      ∏ j, cf ρ A.sim (fun _ _ => 1) s.2 x j (s.1 j) := by
  rw [LikP.lik_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : s.1 j with _ | ⟨b, _ | _⟩
  · simp [LikP.fac, cf, sm_one]
  · have := (sub_pos.2 (hg1 j b)).ne'
    simp only [LikP.fac, cf, sm_one, Acts.sim]
    field_simp
  · have := (hg0 j b).ne'
    have hz : logRatio (ρ ^ 2) (fun _ : ι => (0 : ℝ)) x = 0 := Sst_zero _ _
    simp only [LikP.fac, cf, accF, LikP.nI_eq hρ, Acts.S, Acts.sim, hz, Real.exp_zero, one_mul]
    field_simp

lemma uD_sim (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : uD ρ A.sim d = 0 := by
  unfold uD
  refine sum_eq_zero fun j _ => ?_
  rcases d j with _ | ⟨b, _ | _⟩
  · rfl
  · rfl
  · funext i; simp [Acts.vt, Acts.sim]

lemma pf_one (w : ι → ℝ) (d : Dst J V) :
    ∏ j, pf (V := V) (fun (_ : J) (_ : ι → ℝ) => (1 : ℝ)) w j (d j) = 1 := by
  refine prod_eq_one fun j _ => ?_
  rcases d j with _ | ⟨b, _ | _⟩ <;> rfl

lemma dens_sim (S : Source Ξ ι) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A : Acts Y V)
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (s : St ι J V) :
    Integrable (fun z => S.F ρ (merge (AccC Y s.1)ᶜ s.2 z)) (gaussian ι) ∧
    Rp S ρ A.sim s = mg (AccC Y s.1)ᶜ (S.F ρ) s.2 := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have H := core S h0 h1 A.sim s.1 (fun _ _ => 1) (fun _ => tame_one) (fun _ _ _ _ => rfl) s.2
  simp only [pf_one, uD_sim, sub_zero, one_mul] at H
  refine ⟨H.1, ?_⟩
  rw [Rp, Dens, ← H.2]
  exact Ex_congr S fun x => lik_sim hρ A hg0 hg1 s x

end IdealP

open Mldsa.LawG.Ad.IdealP in
theorem specIdealA : SpecIdealA Ξ ι J V := by
  intro Y S ρ Smax gb A h0 h1 hg0 hg1
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have mFu : ∀ u : ι → ℝ, Measurable fun w : ι → ℝ => S.F ρ (w - u) := fun u =>
    (measurable_F S hρ).comp (measurable_id.sub_const _)
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s j Φ hj hΦ hdΦ => ?_, fun j b x => ?_,
    fun j b x => ?_⟩
  ·
    obtain ⟨hi, he⟩ := dens_ideal S h0 h1 Smax gb A hg0 hg1 s
    rw [he, PP, TP, ← Unt_union]
    rw [← Unt_union] at hi
    exact mg_union _ _ ((measurable_WD ρ Smax gb A s.1).mul (mFu _)) s.2 hi
  ·
    obtain ⟨hi, he⟩ := dens_sim S h0 h1 A hg0 hg1 s
    rw [he, QQ, TQ, ← Unt_union]
    rw [← Unt_union] at hi
    exact mg_union _ _ (measurable_F S hρ) s.2 hi
  ·
    refine IdealP.Ex_pos S fun x => ?_
    rw [LikP.lik_eq]
    refine prod_pos fun j _ => ?_
    rcases h : s.1 j with _ | ⟨b, _ | _⟩
    · simp [LikP.fac]
    · have := (sub_pos.2 (hg1 j b)).ne'
      simp [LikP.fac, Acts.sim, this]
    · have := hg0 j b
      simp only [LikP.fac, Acts.sim, LikP.nI_eq hρ]
      exact mul_pos (div_pos this this) (prod_pos fun i _ => k1_pos hφ _ _)
  ·
    have hfree : isRej (s.1 j) = false := by rw [hj]; rfl
    let Ψ : J → (ι → ℝ) → ℝ := fun j' => if j' = j then Φ else Ψi ρ Smax gb A s.1 j'
    have Ψj : Ψ j = Φ := if_pos rfl
    have Ψne : ∀ j', j' ≠ j → Ψ j' = Ψi ρ Smax gb A s.1 j' := fun j' h => if_neg h
    have tΨ : ∀ j', Tame (Ψ j') := fun j' => by
      by_cases h : j' = j
      · rw [h, Ψj]; exact hΦ
      · rw [Ψne j' h]; exact tame_Ψi ρ Smax gb A s.1 j'
    have dΨ : ∀ j', Reads (Y.I j') (Ψ j') := fun j' => by
      by_cases h : j' = j
      · subst h; rw [Ψj]; exact hdΦ
      · rw [Ψne j' h]; exact dep_Ψi ρ Smax gb A s.1 j'
    have H := core S h0 h1 A s.1 Ψ tΨ dΨ s.2
    have cfne : ∀ x j', j' ≠ j → ∀ o : Option (V × Bool), cf ρ A Ψ s.2 x j' o = cf ρ A (Ψi ρ Smax gb A s.1) s.2 x j' o :=
      fun x j' h o => by
        rcases o with _ | ⟨b, _ | _⟩ <;> simp only [cf, Ψne j' h]
    have pfne : ∀ w j', j' ≠ j → ∀ o : Option (V × Bool), pf Ψ w j' o = pf (Ψi ρ Smax gb A s.1) w j' o :=
      fun w j' h o => by
        rcases o with _ | ⟨b, _ | _⟩ <;> simp only [pf, Ψne j' h]
    have lhs : ∀ x, lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * smooth ρ Φ x =
        ∏ j', cf ρ A Ψ s.2 x j' (s.1 j') := fun x => by
      rw [lik_ideal hρ Smax gb A hg0 hg1 s x, Fintype.prod_eq_mul_prod_compl j,
        Fintype.prod_eq_mul_prod_compl j (fun j' => cf ρ A Ψ s.2 x j' (s.1 j')),
        prod_congr rfl fun j' hj' => (cfne x j' (by simpa using hj') (s.1 j')).symm, hj]
      simp only [cf, Ψi_none hj, sm_one, Ψj]
      ring
    have hprod : ∀ w, ∏ j', pf Ψ w j' (s.1 j') = Φ w * WD ρ Smax gb A s.1 w := fun w => by
      rw [← WD_eq, Fintype.prod_eq_mul_prod_compl j,
        Fintype.prod_eq_mul_prod_compl j (fun j' => pf (Ψi ρ Smax gb A s.1) w j' (s.1 j')),
        prod_congr rfl fun j' hj' => pfne w j' (by simpa using hj') (s.1 j'), hj]
      simp only [pf, Ψj, Ψi_none hj]
      ring
    have hf : (fun w => (∏ j', pf Ψ w j' (s.1 j')) * S.F ρ (w - uD ρ A s.1)) =
        fun w => Φ w * (WD ρ Smax gb A s.1 w * S.F ρ (w - uD ρ A s.1)) :=
      funext fun w => by rw [hprod w, mul_assoc]
    rw [hf] at H
    have hpull : ∀ z, Φ z * TP ρ Smax gb A s.1 (S.F ρ) z =
        mg (RejC Y s.1) (fun w => Φ w * (WD ρ Smax gb A s.1 w * S.F ρ (w - uD ρ A s.1))) z :=
      fun z => by
        unfold TP mg
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only
        rw [hdΦ (merge (RejC Y s.1) z w) z fun i hi => LikP.merge_not_mem (not_RejC hfree hi) z w]
    have mf : Measurable fun w => Φ w * (WD ρ Smax gb A s.1 w * S.F ρ (w - uD ρ A s.1)) :=
      hΦ.1.mul ((measurable_WD ρ Smax gb A s.1).mul (mFu _))
    rw [IdealP.Ex_congr S lhs, H.2, ← Unt_union]
    have hi := H.1
    rw [← Unt_union] at hi
    rw [mg_union _ _ mf s.2 hi]
    exact congrArg (fun f => mg (Unt Y s.1) f s.2) (funext fun z => (hpull z).symm)
  ·
    have hw := sm_wl h0 h1 A j b x
    have i1 : Integrable (fun z : ι → ℝ => wl (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z)) (gaussian ι) :=
      int_wl_shift _ _ _
    have i2 : Integrable (fun z : ι → ℝ => psi1 Smax (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z)) (gaussian ι) :=
      int_psi1_shift _ _ _ _
    have e : bI ρ Smax gb A j b x = 1 - A.g j b * smooth ρ (wl (A.vt ρ j b)) x +
        gb * smooth ρ (psi1 Smax (A.vt ρ j b)) x := by
      have j1 : Integrable (fun z : ι → ℝ => 1 - A.g j b * wl (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z))
          (gaussian ι) := (integrable_const (1 : ℝ)).sub (i1.const_mul _)
      have j2 : Integrable (fun z : ι → ℝ => gb * psi1 Smax (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z))
          (gaussian ι) := i2.const_mul _
      unfold bI smooth ut1
      rw [integral_add j1 j2, integral_sub (integrable_const (1 : ℝ)) (i1.const_mul _),
        integral_const_mul, integral_const_mul]
      simp
    rw [e, hw, aI]; ring
  ·
    have hw := sm_wl h0 h1 A j b x
    have i1 : Integrable (fun z : ι → ℝ => wl (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z)) (gaussian ι) :=
      int_wl_shift _ _ _
    have i2 : Integrable (fun z : ι → ℝ => psi1 Smax (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z)) (gaussian ι) :=
      int_psi1_shift _ _ _ _
    refine max_le ?_ (integral_nonneg fun z => psi1_nonneg _ _ _)
    rw [← hw]
    unfold smooth
    have e : ∫ z, wl (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z) ∂(gaussian ι) - Real.exp Smax =
        ∫ z, (wl (A.vt ρ j b) (x + √(1 - ρ ^ 2) • z) - Real.exp Smax) ∂(gaussian ι) := by
      rw [integral_sub i1 (integrable_const _)]; simp
    rw [e]
    exact integral_mono (i1.sub (integrable_const _)) i2 fun z => le_max_left _ _

end Mldsa.LawG.Ad
