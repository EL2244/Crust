import LowerBounds.Reject.Talk.Witness.Open
/-! # Some hidden check on states and coins beats the count

With no message at all, a hidden check that reads the parties' states and coins runs the joint cut. It has a key-free
proof and passes once in 22 attempts at 17 parties, where a check on the responses passes once in 60,000 at best. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory Function Common
open scoped ENNReal

variable {D : Type} [MeasurableSpace D]

/-- The states and coins with which the joint cut at level `g` passes: twice the distance of the coins' sum from 0 lies
below `g` times the product of the ratios. -/
def jointPass {T R n : ℕ} (S : Setting T R n 1 D UnitAddCircle) (g : ℝ) (d : D) : Set (Fin T → Hold R n UnitAddCircle) :=
  {x | 2 * ‖∑ i, (x i).2‖ < g * ∏ i, S.gauss.ratio i (S.chal d 0) (x i).1}

/-- A check on states and coins beats the count at 17 parties. -/
theorem control_states (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    let S := circle65 17 data c
    let p := ∫⁻ d, S.play (jointPass S 0.0474 d) ∂S.data
    S.Ok ∧ Mldsa65 S ∧ S.KeyFree (V := Unit) (fun j d x _ _ s => S.coins j {ω | update x j (s, ω) ∈ jointPass S 0.0474 d})
      p (1 / 2 ^ 64) ∧ 1 / ((22 : ℕ) : ℝ≥0∞) ≤ p := by
  intro S p
  obtain ⟨-, -, ⟨h1, h2, h3, h4⟩, -⟩ := control_open data c hm hc
  have e : ∀ d x k, (∃ tr, (openCut (by norm_num) S 0.0474).Passes d x tr k) ↔ x ∈ jointPass S 0.0474 d :=
    fun d x k => passes_opening (isOpen_jointSet _) d x k
  have ep : (openCut (by norm_num) S 0.0474).pass = p := lintegral_congr fun d => congrArg S.play (Set.ext fun x =>
    ⟨fun ⟨tr, k, h⟩ => (e d x k).1 ⟨tr, h⟩, fun h => let ⟨tr, h'⟩ := (e d x 0).2 h; ⟨tr, 0, h'⟩⟩)
  refine ⟨h1.1, h2, ?_, h4.trans_eq ep⟩
  unfold Plain.ResponseKeyFree at h3
  rw [ep] at h3
  have e2 : (fun (j : Fin 17) d x (_ : Unit) (_ : Fin 1) s => S.coins j {ω | update x j (s, ω) ∈ jointPass S 0.0474 d}) =
      fun j d x _ k s => S.coins j {ω | ∃ tr, (openCut (by norm_num) S 0.0474).Passes d (update x j (s, ω)) tr k} := by
    funext j d x _ k s
    exact congrArg (S.coins j) (Set.ext fun ω => (e d _ k).symm)
  rw [e2]; exact h3

end LowerBounds.Reject.Talk.Check
