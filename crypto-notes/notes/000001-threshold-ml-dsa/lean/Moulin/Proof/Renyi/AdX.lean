import Moulin.Proof.Renyi.AdXPot2

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

namespace XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

open Classical in
noncomputable def Bad (S : Src Ξ ι) (ρ cap : ℝ) (A : Acts Y V) (s : St ι J V) : ℝ :=
  S.Ex fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) s x * (if Good ρ cap A s.1 x then 0 else 1)

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

lemma bad_eq (s : St ι J V) : Rp S ρ A s - Rg S ρ cap A s = Bad S ρ cap A s := by
  unfold Rp Dens Rg Bad
  rw [← ex_sub]
  refine ex_congr S fun x => ?_
  split_ifs <;> ring

lemma Rg_meas (d : Dst J V) : Measurable fun y => Rg S ρ cap A (d, y) := by
  unfold Rg
  refine ex_meas S fun x => ?_
  by_cases h : Good ρ cap A d x
  · simp only [if_pos h]; exact C.lik_meas _ _ d x
  · simp only [if_neg h]; exact measurable_const

lemma Rg_le (s : St ι J V) :
    0 ≤ Rg S ρ cap A s ∧ Rg S ρ cap A s ≤ RR S ρ Smax cap gb ρ0 A s ∧ Rg S ρ cap A s ≤ Rp S ρ A s := by
  refine ⟨ex_nonneg S fun x => ?_, ex_mono S fun x => ?_, ex_mono S fun x => ?_⟩
  · split_ifs
    · exact C.lik_p_nn s x
    · exact le_rfl
  · split_ifs with h
    · exact lik_good C.gate C.W C.gb_lt C.hn s x h
    · exact C.lik_r_nn s x
  · split_ifs
    · exact le_rfl
    · exact C.lik_p_nn s x

lemma sim_step (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none) :
    Estep A (Rp S ρ A.sim) s j b = Rp S ρ A.sim s ∧
      Integrable (fun z => Rp S ρ A.sim (accU Y s j b z)) (γ ι) := by
  have h := estep_dens C.hL C.hρ2 (A := A.sim) C.hg0 C.hg1 S A.sim.p
    (fun j b x => 1 - A.sim.p j b x) s j b hs
  refine ⟨?_, h.2⟩
  have e : Estep A (Rp S ρ A.sim) s j b =
      Estep A.sim (Dens S ρ A.sim A.sim.p fun j b x => 1 - A.sim.p j b x) s j b := rfl
  rw [e, h.1]
  unfold Rp Dens
  exact ex_congr S fun x => by ring

lemma sim_meas (d : Dst J V) : Measurable fun y => Rp S ρ A.sim (d, y) :=
  ex_meas S fun x => ((C.hL Y ρ A.sim C.hρ2 C.hg0 C.hg1).2.2.2 _ _).2.1 d x

lemma simSup : Sup A (Rp S ρ A.sim) :=
  ⟨C.sim_meas, fun s j b hs => (C.sim_step s j b hs).2,
    fun s j b hs => by rw [(C.sim_step s j b hs).1, one_mul]⟩

lemma simSupNeg : Sup A fun s => -Rp S ρ A.sim s :=
  ⟨fun d => (C.sim_meas d).neg, fun s j b hs => (C.sim_step s j b hs).2.neg,
    fun s j b hs => by rw [estep_neg, (C.sim_step s j b hs).1, one_mul]⟩

lemma simInit : Rp S ρ A.sim (init ι J V) = 1 := by
  unfold Rp Dens
  rw [ex_congr S (g := fun _ => (1 : ℝ))
    fun x => ((C.hL Y ρ A.sim C.hρ2 C.hg0 C.hg1).2.2.2 _ _).1 x]
  exact ex_const S 1

theorem potCap :
    Pot A (fun s => Rp S ρ A s - Rg S ρ cap A s)
      (Fintype.card J * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt))) := by
  classical
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tt C.tt_pos
  obtain ⟨pC, pSum, pScale, pFree, pUsed, qC, qSum, qScale, qMono, qFin, pInc, n0, u0, nf⟩ :=
    C.hP Y A (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hη0 := C.η_nn
  have hμ0 := C.μ_nn
  set T := ∑ π, tt π with hT
  have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tt_pos π).le
  set Λ : St ι J V → ℝ := fun s => (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ s) with hΛd
  have hΛ : Sup A Λ :=
    pScale 1 _ (1 + η) (by linarith) (pSum 1 _ _ (pC _) (pScale 1 ΛZ c.m2t C.m2t hZs))
  have hΛn : ∀ s, 0 ≤ Λ s := fun s => by
    simp only [hΛd]; have := hZn s; have := C.m1t; have := C.m2t; positivity
  have hgd : ∀ (s : St ι J V) (j : J) (b : V) (acc : Bool), s.1 j = none → ∀ x,
      (if Good ρ cap A (Function.update s.1 j (some (b, acc))) x then (0 : ℝ) else 1) =
        if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1 :=
    fun s j b acc hs x => by simp only [good_update s.1 j hs b acc x]
  have hacc : ∀ s j b, s.1 j = none → (fun z => Bad S ρ cap A (accU Y s j b z)) = fun z =>
      S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) (accU Y s j b z) x *
        (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1)) :=
    fun s j b hs => funext fun z => by
      unfold Bad
      exact ex_congr S fun x => by rw [← hgd s j b true hs x]; rfl
  have hrej : ∀ s j b, s.1 j = none → Bad S ρ cap A (rejU s j b) =
      S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) (rejU s j b) x *
        (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1)) :=
    fun s j b hs => by
      unfold Bad
      exact ex_congr S fun x => by rw [← hgd s j b false hs x]; rfl
  have hXm : ∀ d, Measurable fun y => Bad S ρ cap A (d, y) := fun d => by
    unfold Bad
    exact ex_meas S fun x =>
      (C.lik_meas A.p (fun j b x => 1 - A.p j b x) d x).mul_const (if Good ρ cap A d x then (0 : ℝ) else 1)
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => Bad S ρ cap A (accU Y s j b z)) (γ ι) := by
    intro s j b hs
    rw [hacc s j b hs]
    exact (estep_core C.hL C.hρ2 C.hg0 C.hg1 S A.p (fun j b x => 1 - A.p j b x) s j b hs _
      (fun _ => 0)).1
  have hstep : ∀ s j b, s.1 j = none → Estep A (Bad S ρ cap A) s j b ≤ Bad S ρ cap A s + Λ s := by
    intro s j b hs
    have core := (estep_core C.hL C.hρ2 C.hg0 C.hg1 S A.p (fun j b x => 1 - A.p j b x) s j b hs
      (fun x => if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then (0 : ℝ) else 1)
      (fun x => if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then (0 : ℝ) else 1)).2
    have eE : Estep A (Bad S ρ cap A) s j b = S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) s x *
        (A.p j b x * (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1) +
          (1 - A.p j b x) * (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1))) := by
      unfold Estep
      rw [hacc s j b hs, hrej s j b hs]
      exact core
    rw [eE]
    obtain ⟨Φ, hΦ, hΦx⟩ := C.step.cap j b
    have hsm : ∀ x, 0 ≤ sm ρ Φ x := C.sm_nn hΦ.nonneg
    have h1 : S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) s x *
        (A.p j b x * (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1) +
          (1 - A.p j b x) * (if Good ρ cap A s.1 x ∧ |A.S ρ j b x| ≤ cap then 0 else 1))) ≤
        S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) s x *
            (if Good ρ cap A s.1 x then 0 else 1) +
          (1 + η) * (lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x)) := by
      refine ex_mono S fun x => ?_
      have hp := C.lik_p_nn s x
      have hi := C.lik_i_pos' s x
      have hnn : 0 ≤ (1 + η) * (lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x) :=
        mul_nonneg (by linarith) (mul_nonneg hi.le (hsm x))
      by_cases hg : Good ρ cap A s.1 x
      · by_cases hc : |A.S ρ j b x| ≤ cap
        · simp only [hg, hc, and_self, if_true, mul_zero, add_zero]
          linarith
        · simp only [hg, hc, and_false, if_false, if_true, mul_one, mul_zero, zero_add]
          have hlt : cap < |A.S ρ j b x| := not_le.1 hc
          have h2 := hΦx x
          rw [if_pos hlt] at h2
          have h3 := lik_good C.gate C.W C.gb_lt C.hn s x hg
          have h4 := (C.lik_bounds s x).2
          have h5 : lik ρ A (aI ρ A) (bI ρ Smax gb A) s x ≤
              lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x := le_mul_of_one_le_right hi.le h2
          have : lik ρ A A.p (fun j b x => 1 - A.p j b x) s x * (A.p j b x + (1 - A.p j b x)) =
              lik ρ A A.p (fun j b x => 1 - A.p j b x) s x := by ring
          nlinarith
      · simp only [hg, false_and, if_false, mul_one]
        have : lik ρ A A.p (fun j b x => 1 - A.p j b x) s x * (A.p j b x + (1 - A.p j b x)) =
            lik ρ A A.p (fun j b x => 1 - A.p j b x) s x := by ring
        linarith
    rw [ex_add, ex_mul] at h1
    have hpair := C.pair_le s j hs hΦ tt C.tt_pos
    have hEW := C.EW_le s.1
    have hZ := hZd s
    have q : S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x) ≤
        c.m1t * (1 + μ + T) + c.m2t * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2t
      have := mul_le_mul_of_nonneg_left (show EWd ρ Smax gb A s.1 + T ≤ 1 + μ + T by linarith) C.m1t
      linarith
    have eB : Bad S ρ cap A s = S.Ex (fun x => lik ρ A A.p (fun j b x => 1 - A.p j b x) s x *
        (if Good ρ cap A s.1 x then 0 else 1)) := rfl
    have eL : Λ s = (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ s) := rfl
    rw [eB, eL]
    have := mul_le_mul_of_nonneg_left q (by linarith : (0 : ℝ) ≤ 1 + η)
    linarith
  have hInc := pInc (Bad S ρ cap A) Λ hXm hXi hΛ hΛn hstep
  have hB0 : ∀ s, 0 ≤ Bad S ρ cap A s := fun s => ex_nonneg S fun x =>
    mul_nonneg (C.lik_p_nn s x) (by split_ifs <;> norm_num)
  refine ⟨fun s => Bad S ρ cap A s + nfree s.1 * Λ s, hInc, fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (hB0 s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    show Rp S ρ A s - Rg S ρ cap A s ≤ Bad S ρ cap A s + nfree s.1 * Λ s
    rw [C.bad_eq s]
    linarith
  · have hB : Bad S ρ cap A (init ι J V) = 0 := by
      unfold Bad
      rw [ex_congr S (g := fun _ => (0 : ℝ)) fun x => by simp [good_init x]]
      exact ex_const S 0
    simp only [hB, n0, zero_add]
    have eL : Λ (init ι J V) = (1 + η) * (c.m1t * (1 + μ + T) + c.m2t * ΛZ (init ι J V)) := rfl
    rw [eL]
    have h1 := mul_le_mul_of_nonneg_left hZi C.m2t
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (c.m1t * (1 + μ + T)))
      (by linarith : (0 : ℝ) ≤ 1 + η)
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h2 hn
    linarith

end Ctx

end C

end XL

theorem specX {Ξ ι J V : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (hL : SpecLik ι J V) (hI : SpecIdealA Ξ ι J V) (hP : SpecPot ι J V) (hT : SpecTame Ξ ι J V)
    (hPr : SpecPrim ι J V) (hPa : SpecPair ι J V) : SpecX Ξ ι J V := by
  intro Y S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P _ nc G tc tt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  have C : XL.Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt :=
    ⟨hL, hI, hP, hT, hPr, hPa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  dsimp only
  exact ⟨C.Pf_pos, C.R_bounds, C.Rg_meas, fun d => C.dens_meas _ _ d, C.Rg_le, C.simSup,
    C.simSupNeg, C.simInit, C.potClip, C.potRho, C.potCap⟩

end Moulin.Proof.Renyi.Ad
