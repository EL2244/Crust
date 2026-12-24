import Rime.Mldsa87.Proof.Lemmas.Part3TokBase
import Rime.Mldsa87.Proof.Lemmas.Spec
import Rime.Proof.Lemmas.Binding.MatHyb
open Rime.Lemmas.Binding Rime.Lemmas.Hints
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical MeasureTheory Function
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_eq_lintegral Ex_map Ex_bind)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply tsum_pi_prod)
open Rime.Lemmas.Hybrids (wP)
set_option linter.unusedSectionVars false
variable {C β X α κ : Type} [MeasurableSpace C] [MeasurableSpace X]

theorem mean_apply [Inhabited β] [Countable β] (μ : Measure C) [IsProbabilityMeasure μ] {k : C → PMF β}
    (hk : ∀ b, Measurable fun c => k c b) (b : β) : mean μ k b = ∫⁻ c, k c b ∂μ := by
  have h1 : ∑' b, ∫⁻ c, k c b ∂μ = 1 := by
    rw [← lintegral_tsum fun b => (hk b).aemeasurable]
    simp [PMF.tsum_coe]
  rw [mean, wP, dif_pos (by rw [h1]; simp), PMF.normalize_apply, h1, inv_one, mul_one]
theorem Ex_mean [Inhabited β] [Countable β] (μ : Measure C) [IsProbabilityMeasure μ] {k : C → PMF β}
    (hk : ∀ b, Measurable fun c => k c b) (f : β → ℝ≥0∞) : Ex (mean μ k) f = ∫⁻ c, Ex (k c) f ∂μ := by
  unfold Ex
  rw [lintegral_tsum fun b => ((hk b).mul_const (f b)).aemeasurable]
  exact tsum_congr fun b => by rw [mean_apply μ hk, lintegral_mul_const _ (hk b)]

theorem pi_bind [Fintype κ] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (P : κ → PMF α)
    (K : α → Measure X) [∀ y, IsProbabilityMeasure (K y)] :
    (Measure.pi fun j => (P j).toMeasure.bind K) = (piPMF P).toMeasure.bind fun y => Measure.pi fun j => K (y j) := by
  have hp : ∀ j, IsProbabilityMeasure ((P j).toMeasure.bind K) := fun j => ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (measurable_of_countable _).aemeasurable, ← Ex_eq_lintegral]
  simp only [fun j => Measure.bind_apply (m := (P j).toMeasure) (f := K) (hs j) (measurable_of_countable _).aemeasurable,
    ← Ex_eq_lintegral, Measure.pi_pi]
  unfold Ex
  rw [← GadgetBinding.tsum_pi_prod]
  exact tsum_congr fun y => by rw [piPMF_apply, Finset.prod_mul_distrib]

theorem lintegral_pi_le [Fintype κ] [DecidableEq κ] [Nonempty X] {μ ν : κ → Measure X} [∀ j, SigmaFinite (μ j)]
    [∀ j, SigmaFinite (ν j)] {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ j, μ j ≤ c • ν j) {f : (κ → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi μ ≤ c ^ Fintype.card κ * ∫⁻ x, f x ∂Measure.pi ν := by
  have key : ∀ (s : Finset κ) (x : κ → X), (∫⋯∫⁻_s, f ∂μ) x ≤ c ^ s.card * (∫⋯∫⁻_s, f ∂ν) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert f hf hi, lmarginal_insert f hf hi, Finset.card_insert_of_notMem hi]
      calc ∫⁻ y, (∫⋯∫⁻_s, f ∂μ) (update x i y) ∂μ i
          ≤ ∫⁻ y, c ^ s.card * (∫⋯∫⁻_s, f ∂ν) (update x i y) ∂(c • ν i) :=
            lintegral_mono' (h i) fun y => ih _
        _ = _ := by
            rw [lintegral_smul_measure, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), smul_eq_mul, pow_succ]
            ring
  have x : κ → X := fun _ => Classical.arbitrary X
  rw [lintegral_eq_lmarginal_univ x, lintegral_eq_lmarginal_univ x]
  exact key Finset.univ x

theorem Ex_pi_one [Fintype κ] [DecidableEq κ] (μ : κ → PMF α) (k : κ) (f : α → ℝ≥0∞) :
    Ex (piPMF μ) (fun x => f (x k)) = Ex (μ k) f := by
  rw [Tokens.Ex_pi_self μ k]
  simp only [update_self, Ex_const]

open Rime.Lemmas.Hints Rime.Lemmas.Hints.H3 Rime.Lemmas.Binding Rime.Lemmas.Tokens in
theorem meas_hint {ι Cl U Kt : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
    [DecidableEq Kt] (w : Wd ι) (mul : U → Cl → Matrix ι ι ℤ) (R' : Cl → ι → ℤ) (u : Kt → U) (h : Kt → ι → ℤ) :
    Measurable fun H => hkL w mul H R' u h := by
  simp only [hkL, PMF.map_apply, Measure.toPMF_apply]
  refine Measurable.ennreal_tsum fun z => ?_
  split_ifs
  · exact ((hintK2 w mul u).measurable_coe (MeasurableSet.singleton z)).comp
      (measurable_flat.comp (Measurable.of_eval fun i => by fun_prop))
  · exact measurable_const

open Rime.Lemmas.Hints Rime.Lemmas.Hints.H3 Rime.Lemmas.Binding Rime.Lemmas.Tokens in
theorem Ex_hint {ι Cl U Kt : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
    [DecidableEq Kt] (w : Wd ι) (mul : U → Cl → Matrix ι ι ℤ) (H : Cl → E ι) (R' : Cl → ι → ℤ) (u : Kt → U)
    (t : (Kt → ι → ℤ) → ℝ≥0∞) : Ex (hkL w mul H R' u) t =
      ∫⁻ z, t (fun a i => z (a, i)) ∂(hintK2 w mul u (Binding.flat fun i => H i + toE (R' i))) := by
  rw [hkL, Ex_map, Ex_eq_lintegral, Measure.toPMF_toMeasure]

theorem r0_three_small (K N : ℕ) (hN : N ≤ 3840) : r0 3 (K * N) ≤ K / 2 ^ 238 := by
  have h := r0_three_le
  have hp : 0 ≤ r0 3 2816 := r0_nonneg (by norm_num) _
  have h2 : (2 : ℝ) ^ (-(242.8 : ℝ)) ≤ 1 / 2 ^ 239 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hm := r0_mono (α := 3) (by norm_num) (Nat.mul_le_mul_left K (hN.trans (show 3840 ≤ 2 * 2816 by norm_num)))
  have e : r0 3 (K * (2 * 2816)) = K * 2 * r0 3 2816 := by
    unfold r0; push_cast; ring
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc _ ≤ _ := hm
    _ = K * 2 * r0 3 2816 := e
    _ ≤ K * 2 * (1 / 2 ^ 239) := by gcongr; exact h.trans h2
    _ = K / 2 ^ 238 := by ring

theorem two_small : (2 : ℝ) ^ (-99.9 : ℝ) + 2 ^ (-(98.5 : ℝ)) ≤ 1 / 2 ^ 98 := by
  have h1 : (2 : ℝ) ^ (-99.9 : ℝ) ≤ 2 ^ (-(99.8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have e1 : (2 : ℝ) ^ (-(99.8 : ℝ)) = 2 ^ (0.2 : ℝ) / 2 ^ 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]; norm_num
  have e2 : (2 : ℝ) ^ (-(98.5 : ℝ)) = 2 ^ (0.5 : ℝ) / 2 ^ 99 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]; norm_num
  have b1 : (2 : ℝ) ^ (0.2 : ℝ) ≤ 1.15 := by
    rw [show (0.2 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
    exact (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by rw [Real.rpow_natCast]; norm_num)
  have b2 : (2 : ℝ) ^ (0.5 : ℝ) ≤ 1.42 := by
    rw [show (0.5 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by rw [Real.rpow_natCast]; norm_num)
  rw [e1] at h1
  rw [e2]
  have c1 : (2 : ℝ) ^ (0.2 : ℝ) / 2 ^ 100 ≤ 1.15 / 2 ^ 100 := by gcongr
  have c2 : (2 : ℝ) ^ (0.5 : ℝ) / 2 ^ 99 ≤ 1.42 / 2 ^ 99 := by gcongr
  exact (add_le_add (h1.trans c1) c2).trans (by norm_num)
end Rime.Lemmas.OneRound.Lat
