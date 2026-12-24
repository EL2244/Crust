import MoulinMajority.Witness.Controls.RunShowBlindAnswer
open Common.Hop Shared.Gauss Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem step_pre' {mem : Member} {lock : Bool} (hB : Blind mem lock) (T : Table G3) (δ : Party G3 → ℕ → Pair)
    (x : Move G3) (k : x.Reply → Prog (Move G3) Move.Reply Fp) (w : World G3) (hw : PreW w)
    (ih : ∀ r (w' : World G3), PreW w' → valR mem lock T δ (k r) (w', s1) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹) :
    avg (stepC mem lock Task.plan (redrawnMode T δ) x (w, s1))
      (fun r => valR mem lock T δ (k r.1) r.2) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  let F : (x.Reply × World G3) × (U1 G3).σ → ℝ≥0∞ := fun r => valR mem lock T δ (k r.1.1) (r.1.2, r.2)
  have hF : ContOk F := by
    refine ⟨fun z W hW => ih z W hW, fun z W o => valR_lost' mem lock T δ (k z) W o, fun z W I => ?_⟩
    obtain ⟨Q, hQ, hQv⟩ := hB T δ (k z) { W with committed := W.committed ++ [(I, 0)] }
    refine ⟨Q, hQ, fun u v => ?_⟩
    have h := hQv { W with committed := W.committed ++ [(I, u)] } ⟨rfl, rfl, rfl, by simp⟩ v false
    simpa [F] using h
  have e : avg (stepC mem lock Task.plan (redrawnMode T δ) x (w, s1)) (fun r => valR mem lock T δ (k r.1) r.2) =
      avg ((answerC mem lock Task.plan (redrawnMode T δ) x w) s1) F := by
    simp only [stepC, StateT.run]
    rw [Tool.Hyb.avg_map]
  rw [e]
  cases x with
  | start j t => exact answer_pre_start mem lock T δ w hw j t F hF
  | reply c r q => exact answer_pre_reply mem lock T δ w hw c r q F hF
  | abort c => exact answer_pre_simple mem lock T δ w hw _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) F hF
  | look => exact answer_pre_simple mem lock T δ w hw _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) F hF
  | online y => exact answer_pre_simple mem lock T δ w hw _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) F hF

theorem preBound_of'' {mem : Member} {lock : Bool} (hB : Blind mem lock) : PreBound' mem lock := by
  intro T δ A
  induction A with
  | ret a => intro w _; simp [valR, pay1, s1]
  | draw q k ih =>
    intro w hw
    simp only [valR] at ih ⊢
    rw [val_draw]
    exact (Tool.Hyb.avg_mono _ fun b => ih b w hw).trans (Tool.Hyb.avg_const _ _).le
  | ask x k ih =>
    intro w hw
    have h := step_pre' hB T δ x k w hw fun r w' hw' => ih r w' hw'
    simp only [valR] at h ⊢
    rw [val_ask]
    exact h

theorem redrawnPays_show'' : RedrawnPays own false := redrawnPays_of' (preBound_of'' blind_show')
theorem redrawnPays_lock'' : RedrawnPays (memberC false true true) true := redrawnPays_of' (preBound_of'' blind_lock')
end MoulinMajority.Ablation.Game
