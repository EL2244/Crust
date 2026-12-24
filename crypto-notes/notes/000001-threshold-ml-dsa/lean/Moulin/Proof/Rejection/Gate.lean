import Moulin.Proof.Outcomes.Defs
import Moulin.Proof.Rejection.Units
open Moulin.Proof.Nonce
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
noncomputable section
namespace Moulin.Rejection.Bridge
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Outcomes Moulin.Proof.Nonce Common Classical
variable {A : Type} {k : ℕ}

def Whole (x : Fin 11264 → ℝ) : Prop := ∀ i, ((⌊x i / κ⌋ : ℤ) : ℝ) = x i / κ
def point (x : Fin 11264 → ℝ) (j : Fin 4) : Pair := slice (fun i => ⌊x i / κ⌋) j
theorem slice_whole {x : Fin 11264 → ℝ} (h : Whole x) (j : Fin 4) : slice x j = κ • real (point x j) := by
  have e (i) : x i = κ * ((⌊x i / κ⌋ : ℤ) : ℝ) := by rw [h i, mul_div_cancel₀ _ κ_pos.ne']
  exact Prod.ext (funext fun _ => e _) (funext fun _ => e _)
def acts (T : Test A k) (B : ℝ) : ActsD tries A (Fin k) where
  v j a := place j (κ • T.ν a)
  supp j _ i hi := if_neg fun h => hi ((mem_tries j i).2 h)
  g _ a d := T.p₀ a d
  p j a d x := if Whole x then T.p a d (point x j)
    else T.p₀ a d * Real.exp (min (Sst (rho ^ 2) (place j (κ • T.ν a)) x) (9 * B))
theorem gate {T : Test A k} {B : ℝ} (h : T.Fair B) :
    GateD rho (1.0000005 * B) (9 * B) (16.8 * B) (369 / 500) (989 / 1000) (1 / 2 ^ 41) (acts T B) := by
  have hS (j a x) : (acts T B).one.S rho j a x = Sst (rho ^ 2) (place j (κ • T.ν a)) x := rfl
  have hW (j a x) (w : Whole x) : (acts T B).one.S rho j a x = theta (T.ν a) (point x j) :=
    S_eq j _ x _ (slice_whole w j)
  have pW (j a d x) (w : Whole x) : (acts T B).p j a d x = T.p a d (point x j) := if_pos w
  have pN (j a d x) (w : ¬ Whole x) :
      (acts T B).p j a d x = T.p₀ a d * Real.exp (min ((acts T B).one.S rho j a x) (9 * B)) := if_neg w
  have hg (j a d) : (acts T B).g j a d = T.p₀ a d := rfl
  have gb (a) : ∑ d, T.p₀ a d ≤ 369 / 500 := (h.p₀_le a).trans_eq (by norm_num)
  have cb (a) : (∑ d, T.p₀ a d) * Real.exp (9 * B) ≤ 989 / 1000 := (h.room a).trans_eq (by norm_num)
  refine ⟨fun j a => ?_, fun _ => h.p₀_nonneg, fun _ => h.p₀_pos, fun _ => gb, fun _ => cb, fun j a d x => ?_,
    fun j a x => ?_, fun j a d x z => ?_, fun j a d x c1 c2 => ?_, fun j a d x c1 c2 => ?_, fun j a x c1 c2 => ?_⟩
  · change Proof.Renyi.sq (place j (κ • T.ν a)) ≤ _
    rw [sq_place, dot_smul, ← κ_sq]
    nlinarith [h.shift_le a, mul_pos κ_pos κ_pos]
  · by_cases w : Whole x
    · rw [pW _ _ _ _ w]; exact h.p_nonneg _ _ _
    · rw [pN _ _ _ _ w]; exact mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le
  · by_cases w : Whole x
    · simp only [pW _ _ _ _ w]; exact h.p_le _ _
    · simp only [pN _ _ _ _ w, ← sum_mul]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_right _ _)) (h.p₀_pos a).le).trans
        ((cb a).trans (by norm_num))
  · by_cases w : Whole x
    · rw [pW _ _ _ _ w]; exact h.shut _ _ _ z
    · rw [pN _ _ _ _ w, show T.p₀ a d = 0 from z, zero_mul]
  · by_cases w : Whole x
    · rw [hW _ _ _ w] at c1 c2 ⊢
      rw [pW _ _ _ _ w, hg]
      exact (h.window a d _ (abs_le.1 c1).1 c2).trans_eq (by ring)
    · rw [pN _ _ _ _ w, min_eq_left c2, hg, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le)
  · by_cases w : Whole x
    · rw [hW _ _ _ w] at c1 c2 ⊢
      rw [pW _ _ _ _ w, hg]
      exact h.above_le a d _ c2 (abs_le.1 c1).2
    · rw [pN _ _ _ _ w, hg]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_left _ _)) (h.p₀_nonneg _ _)).trans
        (le_mul_of_one_le_right (mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le) (by norm_num))
  · by_cases w : Whole x
    · rw [hW _ _ _ w] at c1 c2 ⊢
      simp only [pW _ _ _ _ w, hg]
      have := h.above_ge a _ c2 (abs_le.1 c1).2
      norm_num at this ⊢
      linarith
    · simp only [pN _ _ _ _ w, min_eq_right c2.le, hg, ← sum_mul]
      have e := Real.exp_le_exp.2 c2.le
      have := mul_le_mul_of_nonneg_right (gb a) (sub_nonneg.2 e)
      have : 0 ≤ 1 / 2 ^ 41 * ((∑ d, T.p₀ a d) * Real.exp (9 * B)) :=
        mul_nonneg (by positivity) (mul_nonneg (h.p₀_pos a).le (Real.exp_pos _).le)
      nlinarith

abbrev src := srcG Proof.Nonce.law rho Proof.Nonce.mixer
theorem whole_src (b : Block) : Whole (src.x b) ∧ ∀ j, point (src.x b) j = b.nonce j := by
  have e (i) : src.x b i / κ = (b.mixed i : ℝ) := by rw [src_x, mul_div_cancel_left₀ _ κ_pos.ne']
  refine ⟨fun i => by rw [e, Int.floor_intCast], fun j => ?_⟩
  unfold point Block.nonce
  simp only [e, Int.floor_intCast]
def conv (o : ObsD (Fin k) (Fin 11264)) : Shown k := (o.1.elim 0 Fin.succ, fold o.2)
theorem measurable_conv : Measurable (conv (k := k)) :=
  ((measurable_from_top (f := fun d : Option (Fin k) => d.elim (0 : Fin (k + 1)) Fin.succ)).comp measurable_fst).prodMk
    (measurable_fold.comp measurable_snd)
theorem fold_zero : fold 0 = 0 := by
  have e (j : Fin 4) : slice (0 : Fin 11264 → ℝ) j = 0 := rfl
  simp only [fold, e, sum_const_zero, smul_zero]
theorem map_sum' {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι] {f : α → β} (hf : Measurable f)
    (μ : ι → Measure α) : (∑ i, μ i).map f = ∑ i, (μ i).map f := by
  ext s hs
  simp only [Measure.map_apply hf hs, Measure.coe_finsetSum, Finset.sum_apply]
theorem step_map {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι] {f : α → β} (hf : Measurable f)
    (c : ι → ℝ≥0∞) (μ : ι → Measure α) (c0 : ℝ≥0∞) (a0 : α) :
    (∑ i, c i • μ i + c0 • Measure.dirac a0).map f = ∑ i, c i • (μ i).map f + c0 • Measure.dirac (f a0) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, map_sum' hf]
  simp only [Measure.map_smul _ hf.aemeasurable]
theorem measurable_shown {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (u : ι → ℝ) (c : ℝ) :
    Measurable fun z : ι → ℝ => mask S (u + c • z) :=
  (Ad.Inter.measurable_mask' S).comp (f := fun z : ι → ℝ => u + c • z) (by fun_prop)
theorem slice_add (x y : Fin 11264 → ℝ) (j : Fin 4) : slice (x + y) j = slice x j + slice y j := rfl
theorem slice_smul (c : ℝ) (y : Fin 11264 → ℝ) (j : Fin 4) : slice (c • y) j = c • slice y j := rfl
theorem conv_some (d : Fin k) (y : Fin 11264 → ℝ) : conv (some d, y) = (d.succ, fold y) := rfl
theorem shown_eq (j : Fin 4) (d : Fin k) (u : Fin 11264 → ℝ) (w : RealPair) (h : slice u j = κ • w) :
    ((γ (Fin 11264)).map fun z => ((some d, mask (tries.I j) (u + √(1 - rho ^ 2) • z)) : ObsD (Fin k) (Fin 11264))).map conv =
      noise.map fun ε => ((d.succ, w + ε) : Shown k) := by
  have m1 : Measurable fun z : Fin 11264 → ℝ =>
      ((some d, mask (tries.I j) (u + √(1 - rho ^ 2) • z)) : ObsD (Fin k) (Fin 11264)) :=
    measurable_const.prodMk (measurable_shown _ _ _)
  have m2 : Measurable fun ε : RealPair => ((d.succ, w + ε) : Shown k) := by fun_prop
  have m3 : Measurable fun z : Fin 11264 → ℝ => √((variance : ℝ) / 160) • slice z j :=
    (measurable_slice j).const_smul √((variance : ℝ) / 160)
  rewrite [Measure.map_map measurable_conv m1, ← noise_eq j, Measure.map_map m2 m3]
  generalize γ (Fin 11264) = μ
  refine congrArg (fun f => Measure.map f μ) (funext fun z => ?_)
  rewrite [Function.comp_apply, Function.comp_apply, conv_some]
  rw [fold_mask, slice_add, slice_smul, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ κ_pos.ne', one_smul, noise_scale]
theorem step_eq (T : Test A k) (O : ActsD tries A (Fin k)) (j : Fin 4) (a : A) (b : Block)
    (hv : O.v j a = place j (κ • T.ν a)) (hp : ∀ d, O.p j a d (src.x b) = T.p a d (b.nonce j)) :
    (stepD rho O j a (src.x b)).map conv = T.attempt a (b.nonce j) := by
  have one (d : Fin k) := shown_eq j d (src.x b + O.v j a) (real (b.nonce j) + T.ν a) (by
    rw [slice_add, slice_whole (whole_src b).1, (whole_src b).2, hv, slice_place, smul_add])
  refine (step_map measurable_conv _ _ _ _).trans ?_
  simp only [one, hp]
  unfold Test.attempt
  refine congrArg (_ + _ • Measure.dirac ·) ?_
  simp only [conv, fold_zero, Option.elim]
end Moulin.Rejection.Bridge
