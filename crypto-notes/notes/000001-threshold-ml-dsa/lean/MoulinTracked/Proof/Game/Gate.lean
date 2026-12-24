import MoulinTracked.Proof.Game.Units
import Moulin.Proof.Outcomes.Defs
import Moulin.Proof.Renyi.AdInterBase
open MoulinTracked.Rejection Moulin.Rejection
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
noncomputable section
namespace MoulinTracked.Proof.Game
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Outcomes Common Classical
open Moulin.Rejection (RealPair real dot Test Shown History)
variable {A : Type} {k m H : ℕ} (hH : 2816 * m ≤ H)

def Whole (κ : ℝ) (x : Fin H → ℝ) : Prop := ∀ i, ((⌊x i / κ⌋ : ℤ) : ℝ) = x i / κ
def point (κ : ℝ) (x : Fin H → ℝ) (j : Fin m) : Pair := slice hH (fun i => ⌊x i / κ⌋) j
theorem slice_whole {κ : ℝ} (hκ : 0 < κ) {x : Fin H → ℝ} (h : Whole κ x) (j : Fin m) :
    slice hH x j = κ • real (point hH κ x j) := by
  have e (i) : x i = κ * ((⌊x i / κ⌋ : ℤ) : ℝ) := by rw [h i, mul_div_cancel₀ _ hκ.ne']
  exact Prod.ext (funext fun _ => e _) (funext fun _ => e _)
def acts (ρ κ : ℝ) (T : _root_.Moulin.Rejection.Test A k) (B : ℝ) : ActsD (tries hH) A (Fin k) where
  v j a := place j (κ • T.ν a)
  supp j _ i hi := if_neg fun h => hi ((mem_tries hH j i).2 h)
  g _ a d := T.p₀ a d
  p j a d x := if Whole κ x then T.p a d (point hH κ x j)
    else T.p₀ a d * Real.exp (min (Sst (ρ ^ 2) (place j (κ • T.ν a)) x) (9 * B))
def conv (κ : ℝ) (o : ObsD (Fin k) (Fin H)) : Shown k := (o.1.elim 0 Fin.succ, fold hH κ o.2)
theorem measurable_conv (κ : ℝ) : Measurable (conv (k := k) hH κ) :=
  ((measurable_from_top (f := fun d : Option (Fin k) => d.elim (0 : Fin (k + 1)) Fin.succ)).comp measurable_fst).prodMk
    ((measurable_fold hH κ).comp measurable_snd)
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
theorem slice_add (x y : Fin H → ℝ) (j : Fin m) : slice hH (x + y) j = slice hH x j + slice hH y j := rfl
theorem slice_smul (c : ℝ) (y : Fin H → ℝ) (j : Fin m) : slice hH (c • y) j = c • slice hH y j := rfl
theorem conv_some (κ : ℝ) (d : Fin k) (y : Fin H → ℝ) : conv hH κ (some d, y) = (d.succ, fold hH κ y) := rfl

namespace Tie
variable {Pub Sec : Type} [Fintype Pub] [Fintype Sec]
variable {N : Source Pub Sec m} {W : PSrc Pub Sec (Fin H)} {ρ : ℝ} {mixed : Pub → Sec → Fin H → ℤ} (t : Tie N W ρ mixed)
include t
theorem gate {T : _root_.Moulin.Rejection.Test A k} {B : ℝ} (h : Fair N T B) :
    GateD ρ (1.0000005 * B) (9 * B) (16.8 * B) (369 / 500) (989 / 1000) (1 / 2 ^ 41)
      (acts t.fits ρ (ρ / √N.variance) T B) := by
  have k0 := t.κ_pos; have k2 := t.κ_sq; have hS := t.S_eq
  generalize ρ / √N.variance = κ at *
  set O := acts t.fits ρ κ T B
  have hW (j a x) (w : Whole κ x) : O.one.S ρ j a x = Rejection.theta N (T.ν a) (point t.fits κ x j) :=
    hS j _ x _ (slice_whole _ k0 w j)
  have pW (j a d x) (w : Whole κ x) : O.p j a d x = T.p a d (point t.fits κ x j) := if_pos w
  have pN (j a d x) (w : ¬ Whole κ x) : O.p j a d x = T.p₀ a d * Real.exp (min (O.one.S ρ j a x) (9 * B)) := if_neg w
  have hg (j a d) : O.g j a d = T.p₀ a d := rfl
  have gb (a) : ∑ d, T.p₀ a d ≤ 369 / 500 := (h.p₀_le a).trans_eq (by norm_num)
  have cb (a) : (∑ d, T.p₀ a d) * Real.exp (9 * B) ≤ 989 / 1000 := (h.room a).trans_eq (by norm_num)
  refine ⟨fun j a => ?_, fun _ => h.p₀_nonneg, fun _ => h.p₀_pos, fun _ => gb, fun _ => cb, fun j a d x => ?_,
    fun j a x => ?_, fun j a d x z => ?_, fun j a d x c1 c2 => ?_, fun j a d x c1 c2 => ?_, fun j a x c1 c2 => ?_⟩
  · change _root_.Moulin.Proof.Renyi.sq (place j (κ • T.ν a)) ≤ _
    rw [sq_place t.fits, dot_smul, ← k2]
    nlinarith [h.shift_le a, mul_pos k0 k0]
  · by_cases w : Whole κ x
    · rw [pW _ _ _ _ w]; exact h.p_nonneg _ _ _
    · rw [pN _ _ _ _ w]; exact mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le
  · by_cases w : Whole κ x
    · simp only [pW _ _ _ _ w]; exact h.p_le _ _
    · simp only [pN _ _ _ _ w, ← sum_mul]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_right _ _)) (h.p₀_pos a).le).trans
        ((cb a).trans (by norm_num))
  · by_cases w : Whole κ x
    · rw [pW _ _ _ _ w]; exact h.shut _ _ _ z
    · rw [pN _ _ _ _ w, show T.p₀ a d = 0 from z, zero_mul]
  · by_cases w : Whole κ x
    · rw [hW _ _ _ w] at c1 c2 ⊢
      rw [pW _ _ _ _ w, hg]
      exact (h.window a d _ (abs_le.1 c1).1 c2).trans_eq (by ring)
    · rw [pN _ _ _ _ w, min_eq_left c2, hg, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le)
  · by_cases w : Whole κ x
    · rw [hW _ _ _ w] at c1 c2 ⊢
      rw [pW _ _ _ _ w, hg]
      exact h.above_le a d _ c2 (abs_le.1 c1).2
    · rw [pN _ _ _ _ w, hg]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_left _ _)) (h.p₀_nonneg _ _)).trans
        (le_mul_of_one_le_right (mul_nonneg (h.p₀_nonneg _ _) (Real.exp_pos _).le) (by norm_num))
  · by_cases w : Whole κ x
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
theorem whole_src (a : Pub) (s : Sec) : Whole (ρ / √N.variance) ((W.S a).x s) ∧
    ∀ j, point t.fits (ρ / √N.variance) ((W.S a).x s) j = N.nonce a s j := by
  have e (i) : (W.S a).x s i / (ρ / √N.variance) = (mixed a s i : ℝ) := by
    rw [t.x, mul_div_cancel_left₀ _ t.κ_pos.ne']
  refine ⟨fun i => by rw [e, Int.floor_intCast], fun j => ?_⟩
  rw [t.nonce]
  unfold point
  simp only [e, Int.floor_intCast]
theorem shown_eq (j : Fin m) (d : Fin k) (u : Fin H → ℝ) (w : RealPair) (h : slice t.fits u j = (ρ / √N.variance) • w) :
    ((γ (Fin H)).map fun z => ((some d, mask ((tries t.fits).I j) (u + √(1 - ρ ^ 2) • z)) : ObsD (Fin k) (Fin H))).map
      (conv t.fits (ρ / √N.variance)) = (Rejection.noise N).map fun ε => ((d.succ, w + ε) : Shown k) := by
  have m1 : Measurable fun z : Fin H → ℝ =>
      ((some d, mask ((tries t.fits).I j) (u + √(1 - ρ ^ 2) • z)) : ObsD (Fin k) (Fin H)) :=
    measurable_const.prodMk (measurable_shown _ _ _)
  have m2 : Measurable fun ε : RealPair => ((d.succ, w + ε) : Shown k) := by fun_prop
  have m3 : Measurable fun z : Fin H → ℝ => √(N.variance / N.split) • slice t.fits z j :=
    (measurable_slice _ j).const_smul √(N.variance / N.split)
  rewrite [Measure.map_map (measurable_conv _ _) m1, Rejection.noise, ← noise_eq t.fits _ j, Measure.map_map m2 m3]
  generalize γ (Fin H) = μ
  refine congrArg (fun f => Measure.map f μ) (funext fun z => ?_)
  rewrite [Function.comp_apply, Function.comp_apply, conv_some]
  rw [fold_mask, slice_add, slice_smul, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ t.κ_pos.ne', one_smul,
    t.noise_scale]
theorem step_eq (T : _root_.Moulin.Rejection.Test A k) (O : ActsD (tries t.fits) A (Fin k)) (j : Fin m) (a : A) (α : Pub) (s : Sec)
    (hv : O.v j a = place j ((ρ / √N.variance) • T.ν a)) (hp : ∀ d, O.p j a d ((W.S α).x s) = T.p a d (N.nonce α s j)) :
    (stepD ρ O j a ((W.S α).x s)).map (conv t.fits (ρ / √N.variance)) = attempt N T a (N.nonce α s j) := by
  have one (d : Fin k) := t.shown_eq j d ((W.S α).x s + O.v j a) (real (N.nonce α s j) + T.ν a) (by
    rw [slice_add, slice_whole _ t.κ_pos (t.whole_src α s).1, (t.whole_src α s).2, hv, slice_place, smul_add])
  refine (step_map (measurable_conv _ _) _ _ _ _).trans ?_
  simp only [one, hp]
  unfold attempt
  refine congrArg (_ + _ • Measure.dirac ·) ?_
  simp only [conv, fold_zero, Option.elim]
end Tie
end MoulinTracked.Proof.Game
