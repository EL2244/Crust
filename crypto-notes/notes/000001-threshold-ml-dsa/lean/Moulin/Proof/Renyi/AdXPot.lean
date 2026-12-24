import Moulin.Proof.Renyi.AdXPair
import Moulin.Proof.Renyi.AdXStep

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma estep_dens (hL : SpecLik ι J V) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {A : Acts Y V}
    (hg0 : ∀ j b, 0 < A.g j b) (hg1 : ∀ j b, A.g j b < 1) (S : Src Ξ ι)
    (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none) :
    Estep A (Dens S ρ A al be) s j b = S.Ex (fun x => lik ρ A al be s x * (al j b x + be j b x)) ∧
      Integrable (fun z => Dens S ρ A al be (accU Y s j b z)) (γ ι) := by
  have h := estep_core hL hρ hg0 hg1 S al be s j b hs (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  exact ⟨h.2, h.1⟩

lemma estep_neg {A : Acts Y V} (f : St ι J V → ℝ) (s : St ι J V) (j : J) (b : V) :
    Estep A (fun s => -f s) s j b = -Estep A f s j b := by
  unfold Estep
  rw [integral_neg]
  ring

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

lemma lik_meas (al be : J → V → (ι → ℝ) → ℝ) (d : Dst J V) (x : ι → ℝ) :
    Measurable fun y => lik ρ A al be (d, y) x :=
  ((C.hL Y ρ A C.hρ2 C.hg0 C.hg1).2.2.2 al be).2.1 d x

lemma dens_meas (al be : J → V → (ι → ℝ) → ℝ) (d : Dst J V) :
    Measurable fun y => Dens S ρ A al be (d, y) :=
  ex_meas S fun x => C.lik_meas al be d x

lemma lik_init (al be : J → V → (ι → ℝ) → ℝ) (x : ι → ℝ) : lik ρ A al be (init ι J V) x = 1 :=
  ((C.hL Y ρ A C.hρ2 C.hg0 C.hg1).2.2.2 al be).1 x

lemma lik_acc (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none)
    (z x : ι → ℝ) : lik ρ A al be (accU Y s j b z) x =
      lik ρ A al be s x * (al j b x / A.g j b * nI ρ A j b (accU Y s j b z).2 x) :=
  (((C.hL Y ρ A C.hρ2 C.hg0 C.hg1).2.2.2 al be).2.2 s j b hs x).1 z

lemma lik_rej (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none)
    (x : ι → ℝ) : lik ρ A al be (rejU s j b) x = lik ρ A al be s x * (be j b x / (1 - A.g j b)) :=
  (((C.hL Y ρ A C.hρ2 C.hg0 C.hg1).2.2.2 al be).2.2 s j b hs x).2

lemma EW_le (d : Dst J V) : EWd ρ Smax gb A d ≤ 1 + μ := (C.EW d).2

theorem potClip :
    Pot A (fun s => RR S ρ Smax cap gb ρ0 A s / (1 + mc) ^ nused s.1)
      (1 + Fintype.card J * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc)) := by
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tc C.tc_pos
  obtain ⟨pC, pSum, pScale, pFree, pUsed, qC, qSum, qScale, qMono, qFin, pInc, n0, u0, nf⟩ :=
    C.hP Y A (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  set k := (1 + η) * c.m2c + mc with hk
  have hη0 := C.η_nn
  have hk0 : 0 ≤ k := by rw [hk]; have := C.m2c; have := C.mc_nn; positivity
  have hmc1 : 1 ≤ 1 + mc := by linarith [C.mc_nn]
  set X : St ι J V → ℝ := fun s => RR S ρ Smax cap gb ρ0 A s / (1 + mc) ^ nused s.1 with hX
  have hXm : ∀ d, Measurable fun y => X (d, y) := fun d => by
    simp only [hX]
    exact (C.dens_meas (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) d).div_const _
  have hXacc : ∀ s j b, s.1 j = none → (fun z => X (accU Y s j b z)) =
      fun z => RR S ρ Smax cap gb ρ0 A (accU Y s j b z) / (1 + mc) ^ (nused s.1 + 1) :=
    fun s j b hs => funext fun z => by simp only [hX]; rw [nused_acc s j hs b z]
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (γ ι) := by
    intro s j b hs
    rw [hXacc s j b hs]
    exact (estep_dens C.hL C.hρ2 C.hg0 C.hg1 S _ _ s j b hs).2.div_const _
  have hΛ : Sup A fun s => k * ΛZ s := pScale 1 ΛZ k hk0 hZs
  have hΛn : ∀ s, 0 ≤ k * ΛZ s := fun s => mul_nonneg hk0 (hZn s)
  have hstep : ∀ s j b, s.1 j = none → Estep A X s j b ≤ X s + k * ΛZ s := by
    intro s j b hs
    have e1 : Estep A X s j b =
        Estep A (RR S ρ Smax cap gb ρ0 A) s j b / (1 + mc) ^ (nused s.1 + 1) := by
      unfold Estep
      rw [hXacc s j b hs]
      simp only [hX]
      rw [nused_rej s j hs b, integral_div]
      ring
    obtain ⟨hE, -⟩ := estep_dens C.hL C.hρ2 C.hg0 C.hg1 S (alR ρ Smax cap ρ0 A)
      (beR ρ Smax cap gb ρ0 A) s j b hs
    obtain ⟨Φ, hΦ, hΦx⟩ := C.step.clip j b
    have hclip : ∀ x, alR ρ Smax cap ρ0 A j b x + beR ρ Smax cap gb ρ0 A j b x ≤ 1 + sm ρ Φ x :=
      fun x => by have := exc_le C.gate C.W C.ρ0_nn j b x; have := hΦx x; linarith
    have hsm : ∀ x, 0 ≤ sm ρ Φ x := C.sm_nn hΦ.nonneg
    have h1 : S.Ex (fun x => lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x *
        (alR ρ Smax cap ρ0 A j b x + beR ρ Smax cap gb ρ0 A j b x)) ≤
        S.Ex (fun x => lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x +
          (1 + η) * (lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x)) := by
      refine ex_mono S fun x => ?_
      have hr := C.lik_r_nn s x
      have hb := (C.lik_bounds s x).2
      calc _ ≤ lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x * (1 + sm ρ Φ x) :=
            mul_le_mul_of_nonneg_left (hclip x) hr
        _ = lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x +
            lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x * sm ρ Φ x := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hb (hsm x)
            nlinarith
    rw [ex_add, ex_mul] at h1
    have hpair := C.pair_le s j hs hΦ tc C.tc_pos
    have hPf := C.Pf_ge tc C.tc_pos s
    have hRl := (C.R_bounds s).1
    have hE1 := (C.EW s.1).1
    set E := EWd ρ Smax gb A s.1
    set T := ∑ π, tc π with hT
    set Z := Zt ρ Smax gb A nc.q G tc s
    have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tc_pos π).le
    have hT1 := C.tc_lt
    have hZ0 : 0 ≤ Z := C.Zt_nn tc C.tc_pos s
    set R := RR S ρ Smax cap gb ρ0 A s
    have hRdef : R = S.Ex (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s) := rfl
    set Qp := S.Ex fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x
    have hη1 := C.η_lt
    have hm1 := C.m1c
    have hmc0 := C.mc_nn
    have hmc := C.hmc
    have a1 : (E + T) * (1 - T) ≤ (E - T) * (1 + T) := by nlinarith
    have a2 : (1 + η) * c.m1c * (E + T) * (1 + T) ≤ mc * (1 - η) * (E - T) * (1 + T) := by
      have h3 : c.m1c * (1 + η) * (1 + T) * (E + T) ≤ mc * (1 - η) * (1 - T) * (E + T) :=
        mul_le_mul_of_nonneg_right hmc (by linarith)
      have h4 : mc * (1 - η) * ((E + T) * (1 - T)) ≤ mc * (1 - η) * ((E - T) * (1 + T)) :=
        mul_le_mul_of_nonneg_left a1 (mul_nonneg hmc0 (by linarith))
      nlinarith
    have a3 : (1 + η) * c.m1c * (E + T) ≤ mc * (1 - η) * (E - T) :=
      le_of_mul_le_mul_right a2 (by linarith)
    have a4 : (1 - η) * (E - T) ≤ R + (1 - η) * Z := by
      have : (1 - η) * (E - T - Z) ≤ (1 - η) * PP ρ Smax gb A (S.F ρ) s :=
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
    have hEst : Estep A (RR S ρ Smax cap gb ρ0 A) s j b ≤ (1 + mc) * R + k * Z := by
      rw [RR_eq, hE]
      rw [← hRdef] at h1
      linarith
    rw [e1]
    have hp : (1 + mc) ^ (nused s.1 + 1) = (1 + mc) ^ nused s.1 * (1 + mc) := pow_succ _ _
    have hp1 : (1 : ℝ) ≤ (1 + mc) ^ nused s.1 := one_le_pow₀ hmc1
    have hp0 : (0 : ℝ) < (1 + mc) ^ nused s.1 := by linarith
    have hkZ : k * Z ≤ k * ΛZ s := mul_le_mul_of_nonneg_left (hZd s) hk0
    calc Estep A (RR S ρ Smax cap gb ρ0 A) s j b / (1 + mc) ^ (nused s.1 + 1)
        ≤ ((1 + mc) * R + k * Z) / (1 + mc) ^ (nused s.1 + 1) :=
          div_le_div_of_nonneg_right hEst (by positivity)
      _ = R / (1 + mc) ^ nused s.1 + k * Z / ((1 + mc) ^ nused s.1 * (1 + mc)) := by
          rw [hp]; field_simp
      _ ≤ R / (1 + mc) ^ nused s.1 + k * Z := by
          have : k * Z / ((1 + mc) ^ nused s.1 * (1 + mc)) ≤ k * Z :=
            div_le_self (mul_nonneg hk0 hZ0) (by nlinarith)
          linarith
      _ ≤ X s + k * ΛZ s := by simp only [hX]; linarith
  have hInc := pInc X (fun s => k * ΛZ s) hXm hXi hΛ hΛn hstep
  have hX0 : ∀ s, 0 ≤ X s := fun s => div_nonneg
    (ex_nonneg S fun x => C.lik_r_nn s x) (pow_nonneg (by linarith) _)
  refine ⟨fun s => X s + nfree s.1 * (k * ΛZ s), hInc, fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (hX0 s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    simp only [hX] at this ⊢
    linarith
  · simp only [hX, n0, u0, pow_zero, div_one]
    have hR0 : RR S ρ Smax cap gb ρ0 A (init ι J V) = 1 := by
      rw [RR_eq]; unfold Dens
      rw [ex_congr S fun x => C.lik_init _ _ x, ex_const]
    rw [hR0]
    have := mul_le_mul_of_nonneg_left hZi hk0
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left this hn
    linarith

end Ctx

end C

end Moulin.Proof.Renyi.Ad.XL
