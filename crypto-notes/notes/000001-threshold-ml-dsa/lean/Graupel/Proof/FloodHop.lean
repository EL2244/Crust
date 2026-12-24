import Graupel.Proof.FloodRows
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Function Common Real
open Common.Hop (val)
open scoped ENNReal
variable {S : NoiseSampler} {N T H : ℕ} [NeZero N]

theorem draw_place (k : SmudgeStep) (i : ℕ) : k.draw i = .place ↔ k = .lock := by
  cases k <;> simp only [SmudgeStep.draw] <;> first | (split_ifs <;> simp) | simp
theorem dev_le (k : SmudgeStep) (i : ℕ) : k.dev ≤ (k.draw i).least := by
  cases k <;> simp only [SmudgeStep.draw, SmudgeStep.dev] <;> first | (split_ifs <;> norm_num [NoiseDraw.least]) | exact le_rfl
theorem two_le_dev (k : SmudgeStep) : 2 ≤ k.dev := by cases k <;> norm_num [SmudgeStep.dev]
theorem seats_le (hT : T ≤ 128) (k : SmudgeStep) : k.parties T ≤ 128 := by cases k <;> simp [SmudgeStep.parties, hT]
theorem samp_pos : 0 < samp := by unfold samp; positivity
theorem ratio_nonneg {th : ℝ} (h : 0 ≤ th) : 0 ≤ ratio 16384 th := by unfold ratio; positivity
theorem edge_nonneg (s : ℝ) : 0 ≤ edge 16384 s := by have := eps_pos s; unfold edge; positivity
def _root_.Graupel.SmudgeStep.flat (T : ℕ) (k : SmudgeStep) : ℝ :=
  ratio 16384 (join k.dev) + edge 16384 k.dev + (if k = .lock then ratio 16384 fold else 0) + k.parties T * samp
theorem flat_nonneg (k : SmudgeStep) : 0 ≤ k.flat T := by
  have := ratio_nonneg (join_pos k.dev).le; have := edge_nonneg k.dev; have := ratio_nonneg fold_pos.le; have := samp_pos
  unfold SmudgeStep.flat; split_ifs <;> positivity
theorem three_le {k : SmudgeStep} {s x : ℝ} {η : ℕ} (hs : k.dev ≤ s) (hη : η ≤ k.parties T) :
    three 16384 samp s x η + (if k = .lock then ratio 16384 fold else 0) ≤ 16384 * x ^ 2 / (2 * k.dev ^ 2) + k.flat T := by
  have d := two_le_dev k
  have a := ratio_mono (a := 16384) (by norm_num) (join_pos s).le (join_anti (by linarith) hs)
  have b := edge_anti (a := 16384) (by norm_num) (by linarith) hs
  have c : 16384 * x ^ 2 / (2 * s ^ 2) ≤ 16384 * x ^ 2 / (2 * k.dev ^ 2) := by gcongr
  have e : (η : ℝ) * samp ≤ k.parties T * samp := mul_le_mul_of_nonneg_right (by exact_mod_cast hη) samp_pos.le
  unfold three SmudgeStep.flat; linarith
theorem HopAt.mono {cap : SmudgeStep → ℝ} {L L' : ℝ} (h : HopAt cap T H L) (l : L ≤ L') : HopAt cap T H L' :=
  fun S N _ Q σ α R g p fin s a hS hN le a1 a2 => (h S N Q σ α R g p fin s a hS hN le a1 a2).trans
    (ENNReal.rpow_le_rpow (mul_le_mul_left (ex_mono l) _) (by rw [sub_nonneg, div_le_one (by linarith)]; linarith))
end Graupel.Proof.Flood
