import Rime.Proof.Lemmas.Binding.SmPeelG
import Rime.Proof.Lemmas.Gaussian.HintEasyDG
open Rime.Lemmas.Binding Rime.Lemmas.Hints

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GadgetBinding (prodPMF)
open Rime.Lemmas.Hints (delta r0)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prodPMF_map_add_apply (p q : PMF (ι → ℤ)) (Z : ι → ℤ) :
    ((prodPMF p q).map fun w => w.1 + w.2) Z = ∑' z, p z * q (Z - z) := by
  rw [PMF.map_apply, ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (Z - z)]
  · simp [GadgetBinding.prodPMF_apply]
  · intro y hy
    rw [if_neg]
    intro h; apply hy; rw [h]; abel

theorem delta_two_le_512 : delta 2 ≤ 1 / 512 := by
  refine delta_two_le.trans ?_
  calc (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ (2 : ℝ) ^ (-(9 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 1 / 512 := by rw [Real.rpow_neg (by norm_num)]; norm_num

theorem two_r0_le {r : ℝ} (hr : 2 ≤ r) (n : ℕ) : 2 * r0 r n ≤ n * (4.01 * delta r) := by
  have hr1 : 1 ≤ r := by linarith
  have hq := one_sub_delta_pos hr1
  have h0 := delta_nonneg r
  have hd : delta r ≤ 1 / 512 := (delta_antitone (by norm_num) hr).trans delta_two_le_512
  have h1 : 2 * delta r / (1 - delta r) ≤ 2.005 * delta r := by
    rw [div_le_iff₀ hq]; nlinarith
  have h2 := r0_le hr1 n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h1 hn]

theorem cv_le {r : ℝ} (hr : 2 ≤ r) :
    cv r ι ≤ ENNReal.ofReal (Real.exp (Fintype.card ι * (4.01 * delta r))) := by
  unfold cv
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by have := two_r0_le hr (Fintype.card ι); linarith))

theorem le_of_cw {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (h : r ≤ a * b / √(a ^ 2 + b ^ 2)) :
    r ≤ a ∧ r ≤ b ∧ r ≤ √(a ^ 2 + b ^ 2) := by
  have hs : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hla : a ≤ √(a ^ 2 + b ^ 2) := by
    calc a = √(a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have hlb : b ≤ √(a ^ 2 + b ^ 2) := by
    calc b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have h1 : a * b / √(a ^ 2 + b ^ 2) ≤ a := by
    rw [div_le_iff₀ hs]; nlinarith
  have h2 : a * b / √(a ^ 2 + b ^ 2) ≤ b := by
    rw [div_le_iff₀ hs]; nlinarith
  exact ⟨h.trans h1, h.trans h2, (h.trans h1).trans hla⟩

end

theorem convB_holds : ConvB := by
  intro ι _ _ a b m m' r hr hab hcw
  have ha : ∀ i, 0 < a i := fun i => (hab i).1
  have hb : ∀ i, 0 < b i := fun i => (hab i).2
  have hu : ∀ i, 0 < √(a i ^ 2 + b i ^ 2) := fun i => Real.sqrt_pos.2 (by have := ha i; positivity)
  have hle := fun i => le_of_cw (ha i) (hb i) (hcw i)
  have hu2 : ∀ i, √(a i ^ 2 + b i ^ 2) ^ 2 = a i ^ 2 + b i ^ 2 := fun i =>
    Real.sq_sqrt (by have := ha i; positivity)
  unfold Within
  intro Z
  obtain ⟨c1, c2⟩ := conv_within (α := r) (by linarith) ha hb hu hu2 (fun i => (hle i).1)
    (fun i => (hle i).2.1) (fun i => (hle i).2.2) (fun i => hcw i) m m' Z
  rw [prodPMF_map_add_apply, DG_eq_Dpmf a m ha, DG_eq_Dpmf b m' hb,
    DG_eq_Dpmf (fun i => √(a i ^ 2 + b i ^ 2)) (m + m') hu]
  have hc := cv_le (ι := ι) hr
  exact ⟨c1.trans (by gcongr), c2.trans (by gcongr)⟩

end Rime.Lemmas.GaussianHints
