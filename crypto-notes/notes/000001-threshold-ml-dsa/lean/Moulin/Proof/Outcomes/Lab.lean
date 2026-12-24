import Moulin.Proof.Outcomes.Defs
import Moulin.Proof.Renyi.AdXBase

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V D : Type}
  [Fintype D] {Y : Layout ι J}

namespace ActsD

variable (A : ActsD Y V D)

noncomputable def w (j : J) (a : V) (d : D) : ℝ := A.g j a d / ∑ d', A.g j a d'

def Win (ρ Smax cap : ℝ) (j : J) (a : V) (x : ι → ℝ) : Prop :=
  |A.one.S ρ j a x| ≤ cap ∧ A.one.S ρ j a x ≤ Smax

open Classical in
noncomputable def lab (ρ Smax cap : ℝ) : Acts Y (V × D) where
  v j b := A.v j b.1
  supp j b i hi := A.supp j b.1 i hi
  g j b := ∑ d, A.g j b.1 d
  p j b x := if A.Win ρ Smax cap j b.1 x ∧ A.g j b.1 b.2 ≠ 0 then A.p j b.1 b.2 x / A.w j b.1 b.2
    else min ((∑ d, A.g j b.1 d) * Real.exp (A.one.S ρ j b.1 x)) ((∑ d, A.g j b.1 d) * Real.exp Smax)

noncomputable def alL (j : J) (b : V × D) (x : ι → ℝ) : ℝ := A.p j b.1 b.2 x / A.w j b.1 b.2

open Classical in
noncomputable def beL (ρ Smax cap : ℝ) (j : J) (b : V × D) (x : ι → ℝ) : ℝ :=
  if A.Win ρ Smax cap j b.1 x then 1 - (A.lab ρ Smax cap).p j b x else 1 - ∑ d, A.p j b.1 d x

noncomputable def EstepD (ρ Smax cap : ℝ) (f : St ι J (V × D) → ℝ) (s : St ι J (V × D)) (j : J)
    (a : V) : ℝ :=
  ∑ d, A.w j a d * Estep (A.lab ρ Smax cap) f s j (a, d)

end ActsD

structure SupGD (ρ Smax cap : ℝ) (A : ActsD Y V D) (σ : ℝ) (f : St ι J (V × D) → ℝ) : Prop where
  meas : ∀ dd, Measurable fun y => f (dd, y)
  int : ∀ s j b, s.1 j = none → Integrable (fun z => f (accU Y s j b z)) (γ ι)
  le : ∀ s j a, s.1 j = none → A.EstepD ρ Smax cap f s j a ≤ σ * f s

variable {Ξ : Type} [Fintype Ξ]

noncomputable def RpL (S : Src Ξ ι) (ρ Smax cap : ℝ) (A : ActsD Y V D) : St ι J (V × D) → ℝ :=
  Dens S ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap)

open Classical in
noncomputable def RgL (S : Src Ξ ι) (ρ Smax cap : ℝ) (A : ActsD Y V D) (s : St ι J (V × D)) : ℝ :=
  S.Ex fun x => if Good ρ cap (A.lab ρ Smax cap) s.1 x then
    lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x else 0

def BlockPotD (S : Src Ξ ι) (ρ Smax cap : ℝ) (A : ActsD Y V D) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∃ R' Ψ Λ : St ι J (V × D) → ℝ, (∀ dd, Measurable fun y => R' (dd, y)) ∧ (∀ s, 0 ≤ R' s) ∧
    (∀ s, R' s ≤ RpL S ρ Smax cap A s) ∧
    (∀ s, R' s ^ a / Rp S ρ (A.lab ρ Smax cap).sim s ^ (a - 1) ≤ Ψ s) ∧
    SupG (A.lab ρ Smax cap) σ Ψ ∧ Ψ (init ι J (V × D)) ≤ s0 ∧
    SupGD ρ Smax cap A 1 Λ ∧ (∀ s, 0 ≤ Λ s) ∧ (∀ s, RpL S ρ Smax cap A s - R' s ≤ Λ s) ∧
    Λ (init ι J (V × D)) ≤ eps

section Facts

variable {A : ActsD Y V D}

lemma w_nonneg (h0 : ∀ j a d, 0 ≤ A.g j a d) (j : J) (a : V) (d : D) : 0 ≤ A.w j a d :=
  div_nonneg (h0 j a d) (sum_nonneg fun d' _ => h0 j a d')

lemma sum_w (hpos : ∀ j a, 0 < ∑ d, A.g j a d) (j : J) (a : V) : ∑ d, A.w j a d = 1 := by
  unfold ActsD.w
  rw [← sum_div, div_self (hpos j a).ne']

lemma w_ne (hpos : ∀ j a, 0 < ∑ d, A.g j a d) {j : J} {a : V} {d : D} (h : A.g j a d ≠ 0) :
    A.w j a d ≠ 0 := div_ne_zero h (hpos j a).ne'

lemma g_div_w (hpos : ∀ j a, 0 < ∑ d, A.g j a d) {j : J} {a : V} {d : D} (h : A.g j a d ≠ 0) :
    A.g j a d / A.w j a d = ∑ d', A.g j a d' := by
  unfold ActsD.w
  have := (hpos j a).ne'
  field_simp

lemma w_mul_div (hpos : ∀ j a, 0 < ∑ d, A.g j a d) {j : J} {a : V} {d : D} (h : A.g j a d ≠ 0)
    (t : ℝ) : A.w j a d * (t / A.w j a d) = t :=
  mul_div_cancel₀ t (w_ne hpos h)

lemma sum_w_al (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hshut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0) (j : J) (a : V) (x : ι → ℝ) :
    ∑ d, A.w j a d * A.alL j (a, d) x = ∑ d, A.p j a d x := by
  refine sum_congr rfl fun d _ => ?_
  by_cases h : A.g j a d = 0
  · simp [ActsD.alL, ActsD.w, h, hshut j a d x h]
  · exact w_mul_div hpos h _

lemma lab_p_win {ρ Smax cap : ℝ} {j : J} {a : V} {d : D} {x : ι → ℝ}
    (hw : A.Win ρ Smax cap j a x) (h : A.g j a d ≠ 0) :
    (A.lab ρ Smax cap).p j (a, d) x = A.p j a d x / A.w j a d := by
  simp only [ActsD.lab]
  rw [if_pos ⟨hw, h⟩]

lemma lab_p_else {ρ Smax cap : ℝ} {j : J} {a : V} {d : D} {x : ι → ℝ}
    (h : ¬ (A.Win ρ Smax cap j a x ∧ A.g j a d ≠ 0)) :
    (A.lab ρ Smax cap).p j (a, d) x = min ((∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x))
      ((∑ d, A.g j a d) * Real.exp Smax) := by
  simp only [ActsD.lab]
  rw [if_neg h]

lemma sum_w_be (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hshut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0) (ρ Smax cap : ℝ) (j : J) (a : V)
    (x : ι → ℝ) : ∑ d, A.w j a d * A.beL ρ Smax cap j (a, d) x = 1 - ∑ d, A.p j a d x := by
  by_cases hw : A.Win ρ Smax cap j a x
  · have e : ∀ d, A.w j a d * A.beL ρ Smax cap j (a, d) x = A.w j a d - A.p j a d x := fun d => by
      simp only [ActsD.beL]
      rw [if_pos hw, mul_sub, mul_one]
      by_cases h : A.g j a d = 0
      · simp [ActsD.w, h, hshut j a d x h]
      · rw [lab_p_win hw h, w_mul_div hpos h]
    rw [sum_congr rfl fun d _ => e d, sum_sub_distrib, sum_w hpos]
  · have e : ∀ d, A.w j a d * A.beL ρ Smax cap j (a, d) x = A.w j a d * (1 - ∑ d, A.p j a d x) :=
      fun d => by simp only [ActsD.beL]; rw [if_neg hw]
    rw [sum_congr rfl fun d _ => e d, ← sum_mul, sum_w hpos, one_mul]

lemma supGD_of {ρ Smax cap σ : ℝ} {f : St ι J (V × D) → ℝ} (h0 : ∀ j a d, 0 ≤ A.g j a d)
    (hpos : ∀ j a, 0 < ∑ d, A.g j a d) (h : SupG (A.lab ρ Smax cap) σ f) :
    SupGD ρ Smax cap A σ f :=
  ⟨h.meas, h.int, fun s j a hs => by
    calc A.EstepD ρ Smax cap f s j a ≤ ∑ d, A.w j a d * (σ * f s) :=
          sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h.le s j (a, d) hs) (w_nonneg h0 j a d)
      _ = σ * f s := by rw [← sum_mul, sum_w hpos, one_mul]⟩

end Facts

section Gates

variable {ρ bb Smax cap gb cb ρ0 : ℝ} {A : ActsD Y V D}

theorem gate_one (hG : GateD ρ bb Smax cap gb cb ρ0 A) : Gate ρ bb Smax cap gb cb ρ0 A.one := by
  refine ⟨hG.v_le, hG.g_pos, hG.g_le, hG.c_le, fun j a x => sum_nonneg fun d _ => hG.nonneg j a d x,
    hG.le_one, fun j a x h1 h2 => ?_, fun j a x h1 h2 => ?_, hG.above_ge⟩
  · change |∑ d, A.p j a d x - (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x)| ≤
      ρ0 * ((∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x))
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => hG.window j a d x h1 h2)
  · change ∑ d, A.p j a d x ≤ (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) * (1 + ρ0)
    rw [sum_mul, sum_mul]
    exact sum_le_sum fun d _ => hG.above_le j a d x h1 h2

lemma lab_p_nonneg (hG : GateD ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V × D) (x : ι → ℝ) :
    0 ≤ (A.lab ρ Smax cap).p j b x := by
  obtain ⟨a, d⟩ := b
  by_cases hc : A.Win ρ Smax cap j a x ∧ A.g j a d ≠ 0
  · rw [lab_p_win hc.1 hc.2]
    exact div_nonneg (hG.nonneg j a d x) (w_nonneg hG.g_nonneg j a d)
  · rw [lab_p_else hc]
    exact le_min (mul_nonneg (hG.g_pos j a).le (Real.exp_pos _).le)
      (mul_nonneg (hG.g_pos j a).le (Real.exp_pos _).le)

theorem gate_lab (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (hcb : cb * (1 + ρ0) ≤ 1) :
    Gate ρ bb Smax cap gb cb ρ0 (A.lab ρ Smax cap) := by
  have hpos := hG.g_pos
  have hcb1 : cb ≤ 1 := by rcases le_or_gt 0 cb with h | h <;> nlinarith
  have kw : ∀ j a d x, A.Win ρ Smax cap j a x → A.g j a d ≠ 0 →
      |A.p j a d x / A.w j a d - (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x)| ≤
        ρ0 * ((∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x)) := by
    intro j a d x hw h
    have hwpos : 0 < A.w j a d := lt_of_le_of_ne (w_nonneg hG.g_nonneg j a d) (w_ne hpos h).symm
    rw [← g_div_w hpos h]
    rw [show A.p j a d x / A.w j a d - A.g j a d / A.w j a d * Real.exp (A.one.S ρ j a x) =
        (A.p j a d x - A.g j a d * Real.exp (A.one.S ρ j a x)) / A.w j a d by ring,
      show ρ0 * (A.g j a d / A.w j a d * Real.exp (A.one.S ρ j a x)) =
        ρ0 * (A.g j a d * Real.exp (A.one.S ρ j a x)) / A.w j a d by ring, abs_div, abs_of_pos hwpos]
    exact div_le_div_of_nonneg_right (hG.window j a d x hw.1 hw.2) hwpos.le
  refine ⟨fun j b => hG.v_le j b.1, fun j b => hpos j b.1, fun j b => hG.g_le j b.1,
    fun j b => hG.c_le j b.1, fun j b x => lab_p_nonneg hG j b x, ?_, ?_, ?_, ?_⟩
  · rintro j ⟨a, d⟩ x
    by_cases hc : A.Win ρ Smax cap j a x ∧ A.g j a d ≠ 0
    · rw [lab_p_win hc.1 hc.2]
      have k := (abs_le.1 (kw j a d x hc.1 hc.2)).2
      have hE : Real.exp (A.one.S ρ j a x) ≤ Real.exp Smax := Real.exp_le_exp.2 hc.1.2
      have h1 : (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) ≤ cb :=
        (mul_le_mul_of_nonneg_left hE (hpos j a).le).trans (hG.c_le j a)
      have h0 : 0 ≤ (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) :=
        mul_nonneg (hpos j a).le (Real.exp_pos _).le
      nlinarith
    · rw [lab_p_else hc]
      exact (min_le_right _ _).trans ((hG.c_le j a).trans hcb1)
  · rintro j ⟨a, d⟩ x hc hs
    change |A.one.S ρ j a x| ≤ cap at hc
    change A.one.S ρ j a x ≤ Smax at hs
    have hw : A.Win ρ Smax cap j a x := ⟨hc, hs⟩
    change |(A.lab ρ Smax cap).p j (a, d) x - (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x)| ≤
      ρ0 * ((∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x))
    by_cases h : A.g j a d = 0
    · rw [lab_p_else (fun hh => hh.2 h),
        min_eq_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs) (hpos j a).le), sub_self, abs_zero]
      exact mul_nonneg hρ0 (mul_nonneg (hpos j a).le (Real.exp_pos _).le)
    · rw [lab_p_win hw h]
      exact kw j a d x hw h
  · rintro j ⟨a, d⟩ x hc hs
    change |A.one.S ρ j a x| ≤ cap at hc
    change Smax < A.one.S ρ j a x at hs
    have hnw : ¬ (A.Win ρ Smax cap j a x ∧ A.g j a d ≠ 0) := fun h => absurd h.1.2 (not_le.2 hs)
    change (A.lab ρ Smax cap).p j (a, d) x ≤ (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) * (1 + ρ0)
    rw [lab_p_else hnw]
    have h0 : 0 ≤ (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) :=
      mul_nonneg (hpos j a).le (Real.exp_pos _).le
    refine (min_le_left _ _).trans ?_
    nlinarith
  · rintro j ⟨a, d⟩ x hc hs
    change |A.one.S ρ j a x| ≤ cap at hc
    change Smax < A.one.S ρ j a x at hs
    have hnw : ¬ (A.Win ρ Smax cap j a x ∧ A.g j a d ≠ 0) := fun h => absurd h.1.2 (not_le.2 hs)
    change (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) -
        gb * (Real.exp (A.one.S ρ j a x) - Real.exp Smax) - ρ0 * ((∑ d, A.g j a d) * Real.exp Smax) ≤
      (A.lab ρ Smax cap).p j (a, d) x
    rw [lab_p_else hnw,
      min_eq_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs.le) (hpos j a).le)]
    have hE : Real.exp Smax ≤ Real.exp (A.one.S ρ j a x) := Real.exp_le_exp.2 hs.le
    have := mul_le_mul_of_nonneg_right (hG.g_le j a) (sub_nonneg.2 hE)
    nlinarith [mul_nonneg hρ0 (mul_nonneg (hpos j a).le (Real.exp_pos Smax).le)]

theorem stepOK_lab {c : StepC} (hS : StepOK ρ Smax cap gb ρ0 A.one c) :
    StepOK ρ Smax cap gb ρ0 (A.lab ρ Smax cap) c :=
  ⟨fun j b => hS.vt_le j b.1, fun j b => hS.gam_le j b.1, hS.one_le, fun j b => hS.W_l2 j b.1,
    hS.ψ_nonneg, fun j b => hS.ψ_l2 j b.1, fun j b => hS.W_mean j b.1, fun j b => hS.clip j b.1,
    fun j b => hS.rho j b.1, fun j b => hS.cap j b.1⟩

lemma alL_nonneg (hG : GateD ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V × D) (x : ι → ℝ) :
    0 ≤ A.alL j b x :=
  div_nonneg (hG.nonneg j b.1 b.2 x) (w_nonneg hG.g_nonneg j b.1 b.2)

lemma beL_nonneg (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (hcb : cb * (1 + ρ0) ≤ 1)
    (j : J) (b : V × D) (x : ι → ℝ) : 0 ≤ A.beL ρ Smax cap j b x := by
  simp only [ActsD.beL]
  split_ifs
  · linarith [(gate_lab hG hρ0 hcb).le_one j b x]
  · linarith [hG.le_one j b.1 x]

lemma alL_le (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V × D)
    (x : ι → ℝ) (hc : |(A.lab ρ Smax cap).S ρ j b x| ≤ cap) :
    A.alL j b x ≤ alR ρ Smax cap ρ0 (A.lab ρ Smax cap) j b x := by
  obtain ⟨a, d⟩ := b
  have hpos := hG.g_pos
  have e1 : (A.lab ρ Smax cap).g j (a, d) = ∑ d, A.g j a d := rfl
  have e2 : (A.lab ρ Smax cap).S ρ j (a, d) x = A.one.S ρ j a x := rfl
  simp only [alR, Ad.eA, aI]
  rw [if_pos hc, e1, e2]
  rw [e2] at hc
  have hE0 : 0 ≤ (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) :=
    mul_nonneg (hpos j a).le (Real.exp_pos _).le
  by_cases hs : A.one.S ρ j a x ≤ Smax
  · rw [if_pos hs]
    by_cases h : A.g j a d = 0
    · have : A.alL j (a, d) x = 0 := by simp [ActsD.alL, ActsD.w, h]
      rw [this]
      linarith [lab_p_nonneg hG j (a, d) x]
    · rw [lab_p_win ⟨hc, hs⟩ h]
      simp only [ActsD.alL]
      linarith
  · rw [if_neg hs]
    by_cases h : A.g j a d = 0
    · have : A.alL j (a, d) x = 0 := by simp [ActsD.alL, ActsD.w, h]
      rw [this]
      nlinarith
    · have hwpos : 0 < A.w j a d := lt_of_le_of_ne (w_nonneg hG.g_nonneg j a d) (w_ne hpos h).symm
      have hab := hG.above_le j a d x hc (not_le.1 hs)
      simp only [ActsD.alL]
      rw [← g_div_w hpos h]
      rw [div_le_iff₀ hwpos]
      have e : (A.g j a d / A.w j a d * Real.exp (A.one.S ρ j a x) +
          ρ0 * (A.g j a d / A.w j a d * Real.exp (A.one.S ρ j a x))) * A.w j a d =
          A.g j a d * Real.exp (A.one.S ρ j a x) * (1 + ρ0) := by
        field_simp
      rw [e]
      exact hab

lemma beL_le (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (hcb : cb * (1 + ρ0) ≤ 1)
    (hW : IdealW ρ Smax gb (A.lab ρ Smax cap)) (j : J) (b : V × D) (x : ι → ℝ)
    (hc : |(A.lab ρ Smax cap).S ρ j b x| ≤ cap) :
    A.beL ρ Smax cap j b x ≤ beR ρ Smax cap gb ρ0 (A.lab ρ Smax cap) j b x := by
  obtain ⟨a, d⟩ := b
  have hpos := hG.g_pos
  by_cases hs : (A.lab ρ Smax cap).S ρ j (a, d) x ≤ Smax
  · have hw : A.Win ρ Smax cap j a x := ⟨hc, hs⟩
    simp only [ActsD.beL]
    rw [if_pos hw]
    exact good_rej (gate_lab hG hρ0 hcb) hW j (a, d) x hc
  · have hnw : ¬ A.Win ρ Smax cap j a x := fun h => hs h.2
    simp only [ActsD.beL, beR, Ad.eR]
    rw [if_neg hnw, if_pos hc, if_neg hs]
    have e1 : (A.lab ρ Smax cap).g j (a, d) = ∑ d, A.g j a d := rfl
    have e2 : (A.lab ρ Smax cap).S ρ j (a, d) x = A.one.S ρ j a x := rfl
    have hsum := hW.sum j (a, d) x
    have h3 := hW.psi j (a, d) x
    rw [aI_eq, e1, e2] at hsum
    rw [e2] at h3 hs hc
    rw [e1]
    have hab := hG.above_ge j a x hc (not_le.1 hs)
    have h1 : Real.exp Smax < Real.exp (A.one.S ρ j a x) := Real.exp_lt_exp.2 (not_le.1 hs)
    rw [max_eq_left (by linarith)] at h3
    have hgb : 0 < gb := (hpos j a).trans_le (hG.g_le j a)
    have h4 := mul_le_mul_of_nonneg_left h3 hgb.le
    linarith

end Gates

end Moulin.Proof.Outcomes
