import Moulin.Proof.Renyi.AdStepBase
import Moulin.Proof.Renyi.AdStepW
import Moulin.Proof.Renyi.AdTameUpd

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

lemma l2_add_eps {f h : (ι → ℝ) → ℝ} (hf : Tame f) (hh : Tame h) {e : ℝ} (he : 0 < e) :
    ∫ y, (f y + h y) ^ 2 ∂(γ ι) ≤ (1 + e) * ∫ y, f y ^ 2 ∂(γ ι) + (1 + 1 / e) * ∫ y, h y ^ 2 ∂(γ ι) := by
  have pt : ∀ y, (f y + h y) ^ 2 ≤ (1 + e) * f y ^ 2 + (1 + 1 / e) * h y ^ 2 := fun y => by
    have : 0 ≤ e * f y ^ 2 + (1 / e) * h y ^ 2 - 2 * f y * h y := by
      have eq : e * f y ^ 2 + (1 / e) * h y ^ 2 - 2 * f y * h y = (e * f y - h y) ^ 2 / e := by
        field_simp; ring
      rw [eq]; positivity
    nlinarith
  have i1 : Integrable (fun y => (1 + e) * f y ^ 2 + (1 + 1 / e) * h y ^ 2) (γ ι) :=
    ((hf.pow 2).integrable.const_mul _).add ((hh.pow 2).integrable.const_mul _)
  refine (integral_mono ((hf.add hh).pow 2).integrable i1 pt).trans (le_of_eq ?_)
  rw [integral_add ((hf.pow 2).integrable.const_mul _) ((hh.pow 2).integrable.const_mul _),
    integral_const_mul, integral_const_mul]

lemma dep_psi1 {T : Finset ι} {u : ι → ℝ} (hu : ∀ i, i ∉ T → u i = 0) (Smax : ℝ) :
    Dep T (psi1 Smax u) := fun y y' h => by
  unfold psi1; rw [Upd.dep_wl hu y y' h]

lemma supp_smul {T : Finset ι} {u : ι → ℝ} (hu : ∀ i, i ∉ T → u i = 0) (k : ℝ) :
    ∀ i, i ∉ T → (k • u) i = 0 := fun i hi => by simp [hu i hi]

section Att
variable (A : Acts Y V) {ρ Smax gb cb bb κ Aρ : ℝ} (j : J) (b : V)

structure Att (A : Acts Y V) (ρ Smax gb cb bb κ Aρ : ℝ) (j : J) (b : V) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  Aρ_eq : Aρ * ρ ^ 2 = 1
  g_pos : 0 < A.g j b
  g_le : A.g j b ≤ gb
  gb_lt : gb < 1
  c_le : A.g j b * Real.exp Smax ≤ cb
  cb_lt : cb < 1
  v_le : sq (A.v j b) ≤ bb ^ 2 * ρ ^ 2
  bb_pos : 0 < bb
  κ_le : κ * bb ≤ Smax
  κ_nonneg : 0 ≤ κ

variable {A j b}

lemma Att.ρsq_lt (h : Att A ρ Smax gb cb bb κ Aρ j b) : ρ ^ 2 < 1 := by
  have := h.ρ_pos; have := h.ρ_lt; nlinarith

lemma Att.u_le (h : Att A ρ Smax gb cb bb κ Aρ j b) : sq (A.vt ρ j b) ≤ Aρ * bb ^ 2 := by
  have hρ := h.ρ_pos
  rw [sq_vt A hρ, div_le_iff₀ (by positivity)]
  have e : Aρ * bb ^ 2 * ρ ^ 4 = bb ^ 2 * ρ ^ 2 * (Aρ * ρ ^ 2) := by ring
  rw [e, h.Aρ_eq, mul_one]; exact h.v_le

lemma Att.s_le (h : Att A ρ Smax gb cb bb κ Aρ j b) : ρ ^ 2 * sq (A.vt ρ j b) ≤ bb ^ 2 := by
  have hρ := h.ρ_pos
  rw [sq_vt A hρ]
  have e : ρ ^ 2 * (sq (A.v j b) / ρ ^ 4) = sq (A.v j b) / ρ ^ 2 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]; exact h.v_le

lemma Att.g_lt (h : Att A ρ Smax gb cb bb κ Aρ j b) : A.g j b < 1 := h.g_le.trans_lt h.gb_lt

lemma Att.supp (h : Att A ρ Smax gb cb bb κ Aρ j b) : ∀ i, i ∉ Y.I j → A.vt ρ j b i = 0 :=
  fun i hi => Upd.vt_supp A ρ j b hi

theorem Att.W_l2 (h : Att A ρ Smax gb cb bb κ Aρ j b) {e : ℝ} (he : 0 < e) :
    ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤
      (1 + e) * (1 + (A.g j b / (1 - A.g j b)) ^ 2 * (Real.exp (sq (A.vt ρ j b)) - 1)) +
        (1 + 1 / e) * ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) := by
  have hg := h.g_lt
  simp_rw [W1_eq A j b hg]
  rw [← W0_sq A j b hg]
  exact l2_add_eps (tame_W0 A j b) (tame_P A j b) he

lemma Att.W0_le (h : Att A ρ Smax gb cb bb κ Aρ j b) {β Γ : ℝ} (hβ : Aρ * bb ^ 2 ≤ β) (hβ1 : β < 1)
    (hΓ : A.g j b * bb / (1 - A.g j b) ≤ Γ) :
    (A.g j b / (1 - A.g j b)) ^ 2 * (Real.exp (sq (A.vt ρ j b)) - 1) ≤ Aρ * Γ ^ 2 / (1 - β) := by
  have hg := h.g_lt
  have hg0 := h.g_pos
  set v := sq (A.vt ρ j b)
  have hv0 : 0 ≤ v := sq_nonneg' _
  have hv : v ≤ Aρ * bb ^ 2 := h.u_le
  have hv1 : v < 1 := by linarith
  have e1 : Real.exp v - 1 ≤ v / (1 - β) := by
    have h2 : Real.exp v * (1 - v) ≤ 1 := by
      have := Real.add_one_le_exp (-v)
      have h3 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos v]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos v]
  have hΓ0 : 0 ≤ A.g j b * bb / (1 - A.g j b) := by have := h.bb_pos; positivity
  have e2 : (A.g j b / (1 - A.g j b)) ^ 2 * v ≤ Aρ * Γ ^ 2 := by
    have : (A.g j b / (1 - A.g j b)) ^ 2 * v ≤ (A.g j b / (1 - A.g j b)) ^ 2 * (Aρ * bb ^ 2) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    have e3 : (A.g j b / (1 - A.g j b)) ^ 2 * (Aρ * bb ^ 2) = Aρ * (A.g j b * bb / (1 - A.g j b)) ^ 2 := by
      ring
    have hAρ : 0 ≤ Aρ := by
      have := h.Aρ_eq; have := h.ρ_pos
      by_contra hc; push_neg at hc; nlinarith [sq_nonneg ρ]
    have e4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓ0 hΓ 2) hAρ
    linarith
  calc (A.g j b / (1 - A.g j b)) ^ 2 * (Real.exp v - 1)
      ≤ (A.g j b / (1 - A.g j b)) ^ 2 * (v / (1 - β)) := mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
    _ = (A.g j b / (1 - A.g j b)) ^ 2 * v / (1 - β) := by ring
    _ ≤ Aρ * Γ ^ 2 / (1 - β) := div_le_div_of_nonneg_right e2 (by linarith)

lemma Att.P_l2 (h : Att A ρ Smax gb cb bb κ Aρ j b) :
    ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤
      (gb / (1 - gb)) ^ 2 * ∫ y, psi1 Smax (A.vt ρ j b) y ^ 2 ∂(γ ι) := by
  have hg := h.g_lt
  have pt : ∀ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 =
      (gb / (1 - A.g j b)) ^ 2 * psi1 Smax (A.vt ρ j b) y ^ 2 := fun y => by ring
  simp_rw [pt]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
  have hgb0 : 0 ≤ gb := h.g_pos.le.trans h.g_le
  have : gb / (1 - A.g j b) ≤ gb / (1 - gb) :=
    div_le_div_of_nonneg_left hgb0 (by linarith [h.gb_lt]) (by linarith [h.g_le])
  exact pow_le_pow_left₀ (by positivity) this 2

lemma Att.W_mean (h : Att A ρ Smax gb cb bb κ Aρ j b) :
    ∫ y, W1 ρ Smax gb A j b y ∂(γ ι) ≤ 1 + gb / (1 - gb) * ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) := by
  have hg := h.g_lt
  have hg0 := h.g_pos
  have pt : ∀ y, W1 ρ Smax gb A j b y = (1 - A.g j b)⁻¹ * (1 + (-A.g j b * wl (A.vt ρ j b) y +
      gb * psi1 Smax (A.vt ρ j b) y)) := fun y => by
    have hne : 1 - A.g j b ≠ 0 := by linarith
    unfold W1 ut1; field_simp; ring
  simp_rw [pt]
  have i1 : Integrable (fun y => -A.g j b * wl (A.vt ρ j b) y) (γ ι) := (tame_wl _).integrable.const_mul _
  have i2 : Integrable (fun y => gb * psi1 Smax (A.vt ρ j b) y) (γ ι) :=
    ((tame_psi1 _ _).const_mul _).integrable
  have i12 : Integrable (fun y => -A.g j b * wl (A.vt ρ j b) y + gb * psi1 Smax (A.vt ρ j b) y) (γ ι) :=
    i1.add i2
  rw [integral_const_mul, integral_add (integrable_const 1) i12, integral_add i1 i2,
    integral_const_mul, integral_const_mul, int_wl]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hE : 0 ≤ ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) :=
    integral_nonneg fun _ => le_max_right _ _
  have hgb0 : 0 ≤ gb := hg0.le.trans h.g_le
  have hne : 1 - A.g j b ≠ 0 := by linarith
  have e : (1 - A.g j b)⁻¹ * (1 + (-A.g j b * 1 + gb * ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι))) =
      1 + gb / (1 - A.g j b) * ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) := by
    field_simp; ring
  rw [e]
  have : gb / (1 - A.g j b) ≤ gb / (1 - gb) :=
    div_le_div_of_nonneg_left hgb0 (by linarith [h.gb_lt]) (by linarith [h.g_le])
  nlinarith

end Att

end Moulin.Proof.Renyi.Ad.StepP
