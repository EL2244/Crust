import Refine.GlazeSamples.Proof.Share
/-! # The premises on hand over, lift and deal can be met -/
namespace Refine.GlazeSamples.Share
open Aeneas Aeneas.Std Rust glaze_lasting_samples

/-- A shape of 2 of 4 is in range, and party 0 deals values and is handed some. -/
theorem met : ∃ s a, Shaped s a ∧ a.T = 2 ∧ a.N = 4 ∧ 0 ∈ a.dealtBy 0 ∧ 0 < a.handed 0 := by
  refine ⟨⟨params.Form.SAMPLES, 2#usize, 4#usize⟩, ⟨[], 2, 4⟩, ⟨rfl, rfl, rfl, by simp [GlazeLasting.Setup.Ask.Fits]⟩, rfl, rfl, ?_, ?_⟩
  · unfold GlazeLasting.Setup.Ask.dealtBy
    exact List.mem_filter.2 ⟨List.mem_range.2 (by norm_num), by simp [GlazeLasting.Setup.Ask.Near]⟩
  · simp [GlazeLasting.Setup.Ask.handed, GlazeLasting.Setup.Ask.others, List.range_succ, GlazeLasting.Setup.handedFor, GlazeLasting.Setup.Grows]

end Refine.GlazeSamples.Share
