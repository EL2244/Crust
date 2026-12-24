import Common.Ladder.Statement.Counts
import Common.Ladder.Proof.Forgery
import Common.Ladder.Proof.Wide
import Common.Ladder.Statement.Plant
import Common.Tools.Calls
/-! # Gaussian keys, and counts of calls -/
noncomputable section
namespace Common.Ladder
open Real

theorem gaussianKey : GaussianKey := fun W a1 a2 u full ω B hW h1 h2 => by
  obtain ⟨-, f, r⟩ := wideGaussian W a1 a2 u (toMlwe W full ω B) h1 h2
  have e : W.nma full (gaussAt a1 a2 u) ω B = onReal W (gaussAt a1 a2 u) (toMlwe W full ω B) := nma_eq ..
  have l : onUniform W (toMlwe W full ω B) ≤ W.stmsis65 (toStmsis W full B) := uniform_le hW full ω B
  have p : 0 ≤ W.mlwe65 (widenM (restAt a1 a2 u) (toMlwe W full ω B)) + onUniform W (toMlwe W full ω B) := by
    rw [World.mlwe65, ← mlwe_conv]
    exact (sub_add_cancel _ _).ge.trans' (pr_nonneg _ _)
  refine ⟨e ▸ f.trans (by gcongr), fun α hα => e ▸ (r α hα).trans ?_⟩
  have : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; exact hα.le
  gcongr
theorem keySizes : KeySizes := by
  have a := slack_le 6.2 13 1.42 0.35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := slack_le 20 140 1.35 0.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, by linarith [show (1408 : ℝ) * (1.35 * (1 / 2 ^ 140)) ≤ 1 / 2 ^ 128 by norm_num], ?_⟩
  · rw [← exp_log two_pos]
    exact exp_le_exp.2 (by linarith [log_two_gt_d9, show (2816 : ℝ) * (1.42 * (1 / 2 ^ 13)) ≤ 0.69 by norm_num])
  · have p : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
    have e : (1 : ℝ) / 2 ^ 135 ≤ exp (-2 * π ^ 2 * 19 ^ 2 / 81) := by
      rw [show (1 : ℝ) / 2 ^ 135 = exp (-((135 : ℕ) * log 2)) by rw [exp_neg, exp_nat_mul, exp_log two_pos, one_div]]
      exact exp_le_exp.2 (by push_cast; linarith [log_two_gt_d9])
    unfold slack
    generalize exp (-2 * π ^ 2 * 19 ^ 2 / 81) = x at *
    have : 0 ≤ x ^ 4 := by positivity
    linarith [show (1 : ℝ) / 2 ^ 128 ≤ 2816 * (1 / 2 ^ 135) by norm_num]
theorem counts : Counts := fun W o n k hh => by
  refine ⟨fun ν D h a t _ => h _ _, fun N χ D τ h a t _ => h _ _,
    fun B h x _ => h _, fun B n' ω h h' => ⟨fun a x => ?_, fun x => (h _).bind fun _ => h' _ _⟩,
    fun B m h hm => ⟨fun a => (h a).bind (b := 0) fun _ => trivial, ?_⟩, fun N B δ ok ω τ h a t => ⟨fun _ _ => ?_, fun _ => ?_⟩,
    fun b B h a t => (h a t).bind (b := 0) fun _ => trivial⟩
  · exact ((h a).bind fun _ => (h' _ _).bind fun _ => .accepts hh ..).mono (by omega)
  · have l : ∀ pk m s, (lastInput (W := W) pk m s).Calls o (4 * k) := fun pk m s =>
      ((Prog.Calls.recompute hh pk m s).bind fun _ => (hh _).bind fun _ => .pure _ 0).mono (by omega)
    exact (hm.bind fun _ => (h _).bind fun _ => (l ..).bind fun _ => (l ..).bind fun _ => .pure _ 0).mono (by omega)
  · exact (h _ _).bind fun _ => (Prog.Calls.accepts hh ..).bind (b := 0) fun _ => trivial
  · exact (h _ _).bind fun _ => (Prog.Calls.recompute hh ..).bind (b := 0) fun _ => trivial
theorem plantedCount : PlantedCount := fun _ _ _ _ _ _ hh h _ _ _ _ =>
  (h _ _).bind fun _ => (Prog.Calls.recompute hh ..).bind (b := 0) fun _ => trivial
end Common.Ladder
