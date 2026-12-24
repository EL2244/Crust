import Moulin.Proof.Renyi.AdTame
import Moulin.Proof.Renyi.AsmClipSm
import Moulin.Proof.Renyi.AsmClipWBase

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

lemma sm_eq (ρ : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : Ad.sm ρ Φ x = Clip.sm ρ Φ x := rfl

lemma int_shift {G : (ι → ℝ) → ℝ} (hG : Tame G) (x : ι → ℝ) (c : ℝ) :
    Integrable (fun z => G (x + c • z)) (γ ι) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  have hm : Measurable fun z : ι → ℝ => G (x + c • z) := hG.meas.comp (by fun_prop)
  refine ((TameP.integrable_expl1 (K * |c|)).const_mul (C * Real.exp (K * TameP.l1 x))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (b _).trans ?_
  have h1 := TameP.l1_add_le x (c • z)
  rw [TameP.l1_smul] at h1
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  nlinarith [TameP.l1_nonneg z, abs_nonneg c]

lemma sm_add {ρ : ℝ} {f h : (ι → ℝ) → ℝ} (hf : Tame f) (hh : Tame h) (x : ι → ℝ) :
    Ad.sm ρ (fun y => f y + h y) x = Ad.sm ρ f x + Ad.sm ρ h x :=
  integral_add (int_shift hf x _) (int_shift hh x _)

lemma sm_const_mul {ρ : ℝ} (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Ad.sm ρ (fun y => c * f y) x = c * Ad.sm ρ f x := integral_const_mul _ _

lemma sm_const (ρ c : ℝ) (x : ι → ℝ) : Ad.sm ρ (fun _ => c) x = c := by simp [Ad.sm]

lemma sm_sum {ρ : ℝ} {κ : Type} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} (hf : ∀ k ∈ s, Tame (f k))
    (x : ι → ℝ) : Ad.sm ρ (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, Ad.sm ρ (f k) x :=
  integral_finsetSum _ fun k hk => int_shift (hf k hk) x _

lemma sm_nonneg {ρ : ℝ} {f : (ι → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ι → ℝ) : 0 ≤ Ad.sm ρ f x :=
  integral_nonneg fun _ => hf _

lemma sq_vt (A : Acts Y V) {ρ : ℝ} (hρ : 0 < ρ) (j : J) (b : V) :
    sq (A.vt ρ j b) = sq (A.v j b) / ρ ^ 4 := by
  rw [Acts.vt, Clip.sq_smul]; field_simp

lemma S_eq (A : Acts Y V) {ρ : ℝ} (hρ : 0 < ρ) (j : J) (b : V) (x : ι → ℝ) :
    A.S ρ j b x = -(x ⬝ᵥ A.vt ρ j b) - ρ ^ 2 * sq (A.vt ρ j b) / 2 := by
  rw [Acts.S, Sst, sq_vt A hρ, Acts.vt, dotProduct_smul, smul_eq_mul]
  field_simp

lemma sm_wl_k {ρ : ℝ} (h1 : ρ ^ 2 < 1) (k : ℝ) (u x : ι → ℝ) :
    Ad.sm ρ (wl (k • u)) x = Real.exp (-k * (x ⬝ᵥ u) - ρ ^ 2 * (k ^ 2 * sq u) / 2) := by
  rw [sm_eq, Clip.sm_wl h1, dotProduct_smul, smul_eq_mul, Clip.sq_smul]; ring_nf

lemma exp_kS (A : Acts Y V) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ^ 2 < 1) (j : J) (b : V) (k : ℝ)
    (x : ι → ℝ) : Real.exp (k * A.S ρ j b x) =
      Real.exp (k * (k - 1) * (ρ ^ 2 * sq (A.vt ρ j b)) / 2) * Ad.sm ρ (wl (k • A.vt ρ j b)) x := by
  rw [sm_wl_k h1, ← Real.exp_add, S_eq A hρ]; congr 1; ring

lemma int_wl (u : ι → ℝ) : ∫ y, wl u y ∂(γ ι) = 1 := by
  have h := Clip.integral_exp_dot u (-1) (-(sq u / 2))
  simp only [wl] at *
  rw [show (fun y : ι → ℝ => Real.exp (-(y ⬝ᵥ u) - sq u / 2)) =
    fun y => Real.exp (-1 * (y ⬝ᵥ u) + -(sq u / 2)) from funext fun y => by ring_nf, h]
  simp

lemma int_wl_sq (u : ι → ℝ) : ∫ y, wl u y ^ 2 ∂(γ ι) = Real.exp (sq u) := by
  have h := Clip.integral_exp_dot u (-2) (-sq u)
  rw [show (fun y : ι → ℝ => wl u y ^ 2) = fun y => Real.exp (-2 * (y ⬝ᵥ u) + -sq u) from
    funext fun y => by rw [wl, ← Real.exp_nat_mul]; ring_nf, h]
  congr 1; ring

lemma l2_add {f h : (ι → ℝ) → ℝ} (hf : Tame f) (hh : Tame h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : ∫ y, f y ^ 2 ∂(γ ι) ≤ a ^ 2) (hhb : ∫ y, h y ^ 2 ∂(γ ι) ≤ b ^ 2) :
    ∫ y, (f y + h y) ^ 2 ∂(γ ι) ≤ (a + b) ^ 2 := by
  have pt : ∀ y, (f y + h y) ^ 2 ≤ (1 + b / a) * f y ^ 2 + (1 + a / b) * h y ^ 2 := fun y => by
    have : 0 ≤ (b / a) * f y ^ 2 + (a / b) * h y ^ 2 - 2 * f y * h y := by
      have e : (b / a) * f y ^ 2 + (a / b) * h y ^ 2 - 2 * f y * h y =
          (b * f y - a * h y) ^ 2 / (a * b) := by field_simp; ring
      rw [e]; positivity
    nlinarith
  have i1 : Integrable (fun y => (1 + b / a) * f y ^ 2 + (1 + a / b) * h y ^ 2) (γ ι) :=
    ((hf.pow 2).integrable.const_mul (1 + b / a)).add ((hh.pow 2).integrable.const_mul (1 + a / b))
  refine (integral_mono ((hf.add hh).pow 2).integrable i1 pt).trans ?_
  rw [integral_add ((hf.pow 2).integrable.const_mul _) ((hh.pow 2).integrable.const_mul _),
    integral_const_mul, integral_const_mul]
  have e : (1 + b / a) * a ^ 2 + (1 + a / b) * b ^ 2 = (a + b) ^ 2 := by field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hfa (by positivity : (0 : ℝ) ≤ 1 + b / a)
  have h2 := mul_le_mul_of_nonneg_left hhb (by positivity : (0 : ℝ) ≤ 1 + a / b)
  linarith

lemma l2_sum {κ : Type} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} (hf : ∀ k ∈ s, Tame (f k)) {a : κ → ℝ}
    (ha : ∀ k ∈ s, 0 < a k) (hfa : ∀ k ∈ s, ∫ y, f k y ^ 2 ∂(γ ι) ≤ a k ^ 2) :
    ∫ y, (∑ k ∈ s, f k y) ^ 2 ∂(γ ι) ≤ (∑ k ∈ s, a k) ^ 2 := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst h; simp
  have hA : 0 < ∑ k ∈ s, a k := sum_pos ha h
  have pt : ∀ y, (∑ k ∈ s, f k y) ^ 2 ≤ (∑ k ∈ s, a k) * ∑ k ∈ s, f k y ^ 2 / a k := fun y => by
    have := sq_sum_div_le_sum_sq_div s (fun k => f k y) ha
    rwa [div_le_iff₀ hA, mul_comm] at this
  have iS : Integrable (fun y => ∑ k ∈ s, f k y ^ 2 / a k) (γ ι) :=
    integrable_finsetSum _ fun k hk => ((hf k hk).pow 2).integrable.div_const _
  refine (integral_mono (((Tame.sum s hf).pow 2).integrable) (iS.const_mul _) pt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k hk => ((hf k hk).pow 2).integrable.div_const _,
    pow_two]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hA.le
  rw [integral_div, div_le_iff₀ (ha k hk)]
  have := hfa k hk
  nlinarith [ha k hk]

section
variable (A : Acts Y V) {ρ Smax gb : ℝ} (j : J) (b : V)

lemma W1_eq (hg : A.g j b < 1) (y : ι → ℝ) : W1 ρ Smax gb A j b y =
    (1 - A.g j b * wl (A.vt ρ j b) y) / (1 - A.g j b) +
      gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b) := by
  unfold W1 ut1; ring

lemma tame_W0 : Tame fun y => (1 - A.g j b * wl (A.vt ρ j b) y) / (1 - A.g j b) :=
  ((Tame.const 1).sub ((tame_wl _).const_mul _)).div_const _

lemma tame_P : Tame fun y => gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b) :=
  ((tame_psi1 _ _).const_mul _).div_const _

lemma W0_sq (hg : A.g j b < 1) : ∫ y, ((1 - A.g j b * wl (A.vt ρ j b) y) / (1 - A.g j b)) ^ 2 ∂(γ ι) =
    1 + (A.g j b / (1 - A.g j b)) ^ 2 * (Real.exp (sq (A.vt ρ j b)) - 1) := by
  set g := A.g j b
  set u := A.vt ρ j b
  have h0 : (1 - g) ≠ 0 := by linarith
  have pt : ∀ y, ((1 - g * wl u y) / (1 - g)) ^ 2 =
      1 / (1 - g) ^ 2 * (1 + (-2 * g * wl u y + g ^ 2 * wl u y ^ 2)) := fun y => by
    field_simp; ring
  simp_rw [pt]
  have i1 : Integrable (fun y => -2 * g * wl u y) (γ ι) := (tame_wl u).integrable.const_mul _
  have i2 : Integrable (fun y => g ^ 2 * wl u y ^ 2) (γ ι) := ((tame_wl u).pow 2).integrable.const_mul _
  have i12 : Integrable (fun y => -2 * g * wl u y + g ^ 2 * wl u y ^ 2) (γ ι) := i1.add i2
  rw [integral_const_mul, integral_add (integrable_const 1) i12, integral_add i1 i2,
    integral_const_mul, integral_const_mul, int_wl, int_wl_sq]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

end

end Moulin.Proof.Renyi.Ad.StepP
