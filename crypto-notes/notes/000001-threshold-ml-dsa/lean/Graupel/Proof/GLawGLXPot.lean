import Graupel.Proof.GLawGLXPair
import Graupel.Proof.Rejection.AdIdeal
import Graupel.Proof.Rejection.AdXPot
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb.XL
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame Test Unt RejC QQ NQ ell aI nI StepC NormC NormOK zOf)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma sim_act (A : Tests Y V Λ Ξ) : A.simulated.act = A.act.sim := rfl

section C

variable {S : Source Ξ ι} {ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ} {A : Tests Y V Λ Ξ}
  {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt)
include C

lemma Rp_sim (s : St ι J (V × Λ)) : Rp S ρ A.simulated s = Ad.Rp S ρ A.act.sim s := by
  unfold Rp Dens Ad.Rp Ad.Dens Source.Ex
  refine sum_congr rfl fun ξ _ => ?_
  congr 1
  rw [lik_eq, sim_act]
  unfold Ad.lik
  refine prod_congr rfl fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩
  · rfl
  · have h := (C.D.P0_pos j b.1 b.2).ne'
    show A.P0 j b.1 b.2 * (1 - A.g j b.1 b.2) / A.P0 j b.1 b.2 / (1 - A.g j b.1 b.2) =
      (1 - A.g j b.1 b.2) / (1 - A.g j b.1 b.2)
    rw [mul_div_cancel_left₀ _ h]
  · have h := (C.D.P0_pos j b.1 b.2).ne'
    show A.P0 j b.1 b.2 * A.g j b.1 b.2 / A.P0 j b.1 b.2 / A.g j b.1 b.2 * _ =
      A.g j b.1 b.2 / A.g j b.1 b.2 * _
    rw [mul_div_cancel_left₀ _ h]

lemma sim_QQ (s : St ι J (V × Λ)) : Rp S ρ A.simulated s = QQ Y (S.F ρ) s := by
  rw [C.Rp_sim]; exact (Ad.specIdealA Y S ρ 0 0 A.act C.ρ_pos C.ρ_lt C.hg0 C.hg1).2.1 s

lemma sim_pos (s : St ι J (V × Λ)) : 0 < Rp S ρ A.simulated s := by
  rw [C.Rp_sim]; exact (Ad.specIdealA Y S ρ 0 0 A.act C.ρ_pos C.ρ_lt C.hg0 C.hg1).2.2.1 s

lemma sim_step (s : St ι J (V × Λ)) (j : J) (b : V × Λ) (hs : s.1 j = none) :
    Estep A.act (Ad.Rp S ρ A.act.sim) s j b = Ad.Rp S ρ A.act.sim s ∧
      Integrable (fun z => Ad.Rp S ρ A.act.sim (accU Y s j b z)) (gaussian ι) := by
  have h := Ad.XL.estep_dens Ad.specLik C.hρ2 (A := A.act.sim) C.hg0 C.hg1 S A.act.sim.p
    (fun j b x => 1 - A.act.sim.p j b x) s j b hs
  refine ⟨?_, h.2⟩
  have e : Estep A.act (Ad.Rp S ρ A.act.sim) s j b =
      Estep A.act.sim (Ad.Dens S ρ A.act.sim A.act.sim.p fun j b x => 1 - A.act.sim.p j b x) s j b := rfl
  rw [e, h.1]
  unfold Ad.Rp Ad.Dens
  exact Ad.XL.ex_congr S fun x => by ring

lemma sim_meas (d : Dst J (V × Λ)) : Measurable fun y => Rp S ρ A.simulated (d, y) := by
  simp only [C.Rp_sim]
  exact Ad.XL.ex_meas S fun x =>
    ((Ad.specLik Y ρ A.act.sim C.hρ2 C.hg0 C.hg1).2.2.2 _ _).2.1 d x

lemma simSupNeg : Sup A fun s => -Rp S ρ A.simulated s := by
  refine ⟨fun d => (C.sim_meas d).neg, fun s j b hs => ?_, fun s j a hs => ?_⟩
  · simp only [C.Rp_sim]; exact (C.sim_step s j b hs).2.neg
  · simp only [C.Rp_sim]
    rw [estepL_eq]
    have : ∀ l, A.g j a l * ∫ z, -Ad.Rp S ρ A.act.sim (accU Y s j (a, l) z) ∂(gaussian ι) +
        (1 - A.g j a l) * -Ad.Rp S ρ A.act.sim (rejU s j (a, l)) = -Ad.Rp S ρ A.act.sim s := fun l => by
      have h := (C.sim_step s j (a, l) hs).1
      unfold Estep at h
      rw [integral_neg]
      have e : A.act.g j (a, l) = A.g j a l := rfl
      rw [e] at h
      linarith
    simp_rw [this]
    rw [← sum_mul, C.D.P0_sum, one_mul]

lemma simInit : Rp S ρ A.simulated (init ι J (V × Λ)) = 1 := by
  rw [C.Rp_sim]
  unfold Ad.Rp Ad.Dens
  rw [Ad.XL.ex_congr S (g := fun _ => (1 : ℝ))
    fun x => ((Ad.specLik Y ρ A.act.sim C.hρ2 C.hg0 C.hg1).2.2.2 _ _).1 x]
  exact Ad.XL.ex_const S 1

theorem potEW : Pot A (fun s => (EWd W s.1 - 1) ^ 2)
    (Fintype.card J * (2 * μ * (1 + μ) * m0 + (1 + μ) ^ 2 * v0)) := by
  obtain ⟨liftS, liftP, pAdd, pSmul, pUsed, qC, qAdd, qScale, qMono, pInc⟩ :=
    C.hP Y A (fun j a l => (C.hg0' j a l).le) (fun j a l => (C.hg1' j a l).le)
      (fun j a l => (C.D.P0_pos j a l).le) C.D.P0_sum
  have hAd := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  set κ := 2 * μ * (1 + μ) * m0 + (1 + μ) ^ 2 * v0 with hκ
  have hμ0 := C.μ_nn
  have hκ0 : 0 ≤ κ := by rw [hκ]; have := C.m0_nn; have := C.v0_nn; positivity
  obtain ⟨-, -, hinit, hupd, -⟩ := C.hLin Y ρ A.act W C.D.fam
  have hΛ : Sup A fun _ => κ := liftS 1 _ (hAd.1 κ)
  have hstep : ∀ s j a, s.1 j = none → EstepL A (fun s => (EWd W s.1 - 1) ^ 2) s j a ≤
      (EWd W s.1 - 1) ^ 2 + κ := by
    intro s j a hs
    rw [estepL_eq]
    set E := EWd W s.1
    have hE := C.EW s.1
    have hEn : 0 ≤ E := by linarith [(abs_le.1 hE).1, C.μ_lt]
    have hE1 : E ≤ 1 + μ := by linarith [(abs_le.1 hE).2]
    have e1 : ∀ l, A.g j a l * ∫ z, (EWd W (accU Y s j (a, l) z).1 - 1) ^ 2 ∂(gaussian ι) +
        (1 - A.g j a l) * (EWd W (rejU s j (a, l)).1 - 1) ^ 2 =
        (E - 1) ^ 2 + 2 * (E - 1) * E * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1)) +
          E ^ 2 * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1) ^ 2) := fun l => by
      simp only [(hupd s j (a, l) hs).1, (hupd s j (a, l) hs).2, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      ring
    simp_rw [e1]
    have e2 : ∑ l, A.P0 j a l * ((E - 1) ^ 2 + 2 * (E - 1) * E * ((1 - A.g j a l) *
        (∫ y, W j (a, l) y ∂(gaussian ι) - 1)) + E ^ 2 * ((1 - A.g j a l) *
          (∫ y, W j (a, l) y ∂(gaussian ι) - 1) ^ 2)) =
        (E - 1) ^ 2 * ∑ l, A.P0 j a l + 2 * (E - 1) * E * ∑ l, A.P0 j a l * ((1 - A.g j a l) *
          (∫ y, W j (a, l) y ∂(gaussian ι) - 1)) + E ^ 2 * ∑ l, A.P0 j a l * ((1 - A.g j a l) *
          (∫ y, W j (a, l) y ∂(gaussian ι) - 1) ^ 2) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [e2, C.D.P0_sum, mul_one]
    have m1 := C.D.mean1 j a
    have m2 := C.D.mean2 j a
    set M1 := ∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1))
    set M2 := ∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1) ^ 2)
    have h1 : 2 * (E - 1) * E * M1 ≤ 2 * μ * (1 + μ) * m0 := by
      have a1 : |2 * (E - 1) * E * M1| ≤ 2 * μ * (1 + μ) * m0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hEn]
        have := mul_le_mul hE hE1 hEn hμ0
        have := mul_le_mul this m1 (abs_nonneg _) (by positivity)
        nlinarith
      exact (le_abs_self _).trans a1
    have h2 : E ^ 2 * M2 ≤ (1 + μ) ^ 2 * v0 :=
      mul_le_mul (pow_le_pow_left₀ hEn hE1 2) m2 (le_trans (sum_nonneg fun l _ => by
        have h5 := C.D.P0_pos j a l; have h6 := C.hg1' j a l
        exact mul_nonneg h5.le (mul_nonneg (by linarith) (sq_nonneg _))) (le_refl M2)) (by positivity)
    rw [hκ]; linarith
  have hInc := pInc (fun s => (EWd W s.1 - 1) ^ 2) (fun _ => κ) (fun d => (measurable_const : Measurable fun _ : ι → ℝ => (EWd W d - 1) ^ 2))
    (fun s j b hs => by simp only [(hupd s j b hs).1]; exact integrable_const _) hΛ (fun _ => hκ0) hstep
  refine ⟨_, hInc, fun s => add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hκ0),
    fun s => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hκ0), ?_⟩
  have hn0 := (hAd.2.2.2.2.2.2.2.2.2.2.2).1
  simp only [hinit, sub_self, hn0]
  norm_num

lemma R_eq (s : St ι J (V × Λ)) : RR S ρ A W e e' s = EX S (lik S ρ A
    (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ) (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s) := rfl

lemma R_bounds (s : St ι J (V × Λ)) :
    (1 - η) * PP ρ A.act W (S.F ρ) s ≤ RR S ρ A W e e' s ∧
      RR S ρ A W e e' s ≤ (1 + η) * PP ρ A.act W (S.F ρ) s := by
  rw [C.Pf_eq, C.R_eq]
  constructor
  · rw [← EX_mul]; exact EX_mono S fun ξ => (C.lik_bounds s ξ).1
  · rw [← EX_mul]; exact EX_mono S fun ξ => (C.lik_bounds s ξ).2

lemma lik_r_nn (s : St ι J (V × Λ)) (ξ : Ξ) : 0 ≤ lik S ρ A
    (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ) (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s ξ :=
  le_trans (mul_nonneg (by linarith [C.η_lt]) (C.lik_i_pos s ξ).le) (C.lik_bounds s ξ).1

lemma sm_nn {Φ : (ι → ℝ) → ℝ} (h : ∀ y, 0 ≤ Φ y) (x : ι → ℝ) : 0 ≤ smooth ρ Φ x :=
  integral_nonneg fun _ => h _

set_option maxHeartbeats 1000000 in
theorem potClip :
    Pot A (fun s => RR S ρ A W e e' s / (1 + mc) ^ nused s.1)
      (1 + Fintype.card J * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc)) := by
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tc C.tc_pos
  obtain ⟨liftS, liftP, pAdd, pSmul, pUsed, qC, qAdd, qScale, qMono, pInc⟩ :=
    C.hP Y A (fun j a l => (C.hg0' j a l).le) (fun j a l => (C.hg1' j a l).le)
      (fun j a l => (C.D.P0_pos j a l).le) C.D.P0_sum
  have hAd := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  set k := (1 + η) * c.m2c + mc with hk
  have hη0 := C.η_nn
  have hk0 : 0 ≤ k := by rw [hk]; have := C.m2c; have := C.mc_nn; positivity
  have hmc1 : 1 ≤ 1 + mc := by linarith [C.mc_nn]
  set al : J → V × Λ → Ξ → ℝ := fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ with hal
  set be : J → V × Λ → Ξ → ℝ := fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ with hbe
  set X : St ι J (V × Λ) → ℝ := fun s => RR S ρ A W e e' s / (1 + mc) ^ nused s.1 with hX
  have hXm : ∀ d, Measurable fun y => X (d, y) := fun d => by
    simp only [hX, C.R_eq]
    exact (EX_meas S fun ξ => C.lik_meas al be d ξ).div_const _
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι) := by
    intro s j b hs
    have e0 : (fun z => X (accU Y s j b z)) = fun z =>
        EX S (fun ξ => lik S ρ A al be (accU Y s j b z) ξ * 1) / (1 + mc) ^ (nused s.1 + 1) :=
      funext fun z => by simp only [hX, C.R_eq, mul_one]; rw [Ad.XL.nused_acc s j hs b z]
    rw [e0]
    exact (C.estep_core al be s j b hs (fun _ => 1) (fun _ => 1)).1.div_const _
  have hΛ : Sup A fun s => k * ΛZ s := pSmul 1 ΛZ k hk0 hZs
  have hΛn : ∀ s, 0 ≤ k * ΛZ s := fun s => mul_nonneg hk0 (hZn s)
  have hstep : ∀ s j a, s.1 j = none → EstepL A X s j a ≤ X s + k * ΛZ s := by
    intro s j a hs
    have hR := C.estepL_core al be s j a hs (fun _ _ => 1) (fun _ _ => 1)
      (fun s => EX S (lik S ρ A al be s)) (fun l z => by simp only [mul_one])
      (fun l => by simp only [mul_one])
    have e1 : EstepL A X s j a = EstepL A (fun s => EX S (lik S ρ A al be s)) s j a /
        (1 + mc) ^ (nused s.1 + 1) := by
      rw [estepL_eq, estepL_eq, sum_div]
      refine sum_congr rfl fun l _ => ?_
      simp only [hX, C.R_eq]
      simp_rw [Ad.XL.nused_acc s j hs (a, l), Ad.XL.nused_rej s j hs (a, l)]
      rw [integral_div]
      ring
    obtain ⟨Φ, hΦ, hΦx⟩ := C.D.clip j a
    have hsm : ∀ x, 0 ≤ smooth ρ Φ x := C.sm_nn hΦ.nonneg
    have h1 : EX S (fun ξ => lik S ρ A al be s ξ *
        ∑ l, A.P0 j a l * (al j (a, l) ξ * 1 + be j (a, l) ξ * 1)) ≤
        EX S (fun ξ => lik S ρ A al be s ξ +
          (1 + η) * (lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
            (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ))) := by
      refine EX_mono S fun ξ => ?_
      have hr := C.lik_r_nn s ξ
      have hb := (C.lik_bounds s ξ).2
      have hc : ∑ l, A.P0 j a l * (al j (a, l) ξ * 1 + be j (a, l) ξ * 1) ≤ 1 + smooth ρ Φ (S.x ξ) := by
        have := hΦx ξ
        simp only [hal, hbe, mul_one]
        linarith
      calc _ ≤ lik S ρ A al be s ξ * (1 + smooth ρ Φ (S.x ξ)) := mul_le_mul_of_nonneg_left hc hr
        _ = lik S ρ A al be s ξ + lik S ρ A al be s ξ * smooth ρ Φ (S.x ξ) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hb (hsm (S.x ξ))
            nlinarith
    rw [EX_add, EX_mul] at h1
    have hpair := C.pair_le s j hs hΦ tc C.tc_pos
    have hPf := C.Pf_ge tc C.tc_pos s
    have hRl := (C.R_bounds s).1
    have hE1 := C.EW_lo s.1
    set E := EWd W s.1
    set T := ∑ π, tc π with hT
    set Z := LZt ρ A.act W nc.q G tc s
    have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tc_pos π).le
    have hT1 := C.tc_lt
    have hZ0 : 0 ≤ Z := C.Zt_nn tc C.tc_pos s
    set R := RR S ρ A W e e' s
    have hRdef : R = EX S (lik S ρ A al be s) := rfl
    set Qp := EX S fun ξ => lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
      (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ)
    have hη1 := C.η_lt
    have hm1 := C.m1c
    have hmc0 := C.mc_nn
    have hmc := C.hmc
    have a1 : (E + T) * (1 - μ - T) ≤ (E - T) * (1 - μ + T) := by nlinarith
    have a2 : (1 + η) * c.m1c * (E + T) * (1 - μ + T) ≤ mc * (1 - η) * (E - T) * (1 - μ + T) := by
      have h3 : c.m1c * (1 + η) * (1 - μ + T) * (E + T) ≤ mc * (1 - η) * (1 - μ - T) * (E + T) :=
        mul_le_mul_of_nonneg_right hmc (by linarith [C.μ_lt])
      have h4 : mc * (1 - η) * ((E + T) * (1 - μ - T)) ≤ mc * (1 - η) * ((E - T) * (1 - μ + T)) :=
        mul_le_mul_of_nonneg_left a1 (mul_nonneg hmc0 (by linarith))
      nlinarith
    have a3 : (1 + η) * c.m1c * (E + T) ≤ mc * (1 - η) * (E - T) :=
      le_of_mul_le_mul_right a2 (by linarith [C.μ_lt])
    have a4 : (1 - η) * (E - T) ≤ R + (1 - η) * Z := by
      have : (1 - η) * (E - T - Z) ≤ (1 - η) * PP ρ A.act W (S.F ρ) s :=
        mul_le_mul_of_nonneg_left hPf (by linarith)
      nlinarith
    have a5 : mc * ((1 - η) * (E - T)) ≤ mc * (R + (1 - η) * Z) := mul_le_mul_of_nonneg_left a4 hmc0
    have a7 : mc * ((1 - η) * Z) ≤ mc * Z :=
      mul_le_mul_of_nonneg_left (by nlinarith) hmc0
    have a6 : (1 + η) * Qp ≤ mc * R + k * Z := by
      have h0 : (1 + η) * Qp ≤ (1 + η) * (c.m1c * (E + T) + c.m2c * Z) :=
        mul_le_mul_of_nonneg_left hpair (by linarith)
      calc (1 + η) * Qp ≤ (1 + η) * (c.m1c * (E + T) + c.m2c * Z) := h0
        _ = (1 + η) * c.m1c * (E + T) + (1 + η) * c.m2c * Z := by ring
        _ ≤ mc * (1 - η) * (E - T) + (1 + η) * c.m2c * Z := by linarith [a3]
        _ = mc * ((1 - η) * (E - T)) + (1 + η) * c.m2c * Z := by ring
        _ ≤ mc * (R + (1 - η) * Z) + (1 + η) * c.m2c * Z := by linarith [a5]
        _ = mc * R + mc * ((1 - η) * Z) + (1 + η) * c.m2c * Z := by ring
        _ ≤ mc * R + mc * Z + (1 + η) * c.m2c * Z := by linarith [a7]
        _ = mc * R + k * Z := by rw [hk]; ring
    have hEst : EstepL A (fun s => EX S (lik S ρ A al be s)) s j a ≤ (1 + mc) * R + k * Z := by
      rw [hR]
      rw [← hRdef] at h1
      linarith
    rw [e1]
    have hp : (1 + mc) ^ (nused s.1 + 1) = (1 + mc) ^ nused s.1 * (1 + mc) := pow_succ _ _
    have hp1 : (1 : ℝ) ≤ (1 + mc) ^ nused s.1 := one_le_pow₀ hmc1
    have hp0 : (0 : ℝ) < (1 + mc) ^ nused s.1 := by linarith
    have hkZ : k * Z ≤ k * ΛZ s := mul_le_mul_of_nonneg_left (hZd s) hk0
    calc EstepL A (fun s => EX S (lik S ρ A al be s)) s j a / (1 + mc) ^ (nused s.1 + 1)
        ≤ ((1 + mc) * R + k * Z) / (1 + mc) ^ (nused s.1 + 1) :=
          div_le_div_of_nonneg_right hEst (by positivity)
      _ = R / (1 + mc) ^ nused s.1 + k * Z / ((1 + mc) ^ nused s.1 * (1 + mc)) := by
          rw [hp]; field_simp
      _ ≤ R / (1 + mc) ^ nused s.1 + k * Z := by
          have : k * Z / ((1 + mc) ^ nused s.1 * (1 + mc)) ≤ k * Z :=
            div_le_self (mul_nonneg hk0 hZ0) (one_le_mul_of_one_le_of_one_le hp1 hmc1)
          linarith
      _ ≤ X s + k * ΛZ s := add_le_add le_rfl hkZ
  have hInc := pInc X (fun s => k * ΛZ s) hXm hXi hΛ hΛn hstep
  have hX0 : ∀ s, 0 ≤ X s := fun s => div_nonneg
    (EX_nonneg S fun ξ => C.lik_r_nn s ξ) (pow_nonneg (by linarith) _)
  have hn0 := (hAd.2.2.2.2.2.2.2.2.2.2.2).1
  have hu0 := (hAd.2.2.2.2.2.2.2.2.2.2.2).2.1
  refine ⟨fun s => X s + nfree s.1 * (k * ΛZ s), hInc, fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (hX0 s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    simp only [hX] at this ⊢
    linarith
  · simp only [hX, hn0, hu0, pow_zero, div_one]
    have hR0 : RR S ρ A W e e' (init ι J (V × Λ)) = 1 := by
      rw [C.R_eq, EX_congr S fun ξ => C.lik_init _ _ ξ, EX_const]
    rw [hR0]
    have := mul_le_mul_of_nonneg_left hZi hk0
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left this hn
    linarith

end Ctx

end C

end Mldsa.LawG.Lb.XL
