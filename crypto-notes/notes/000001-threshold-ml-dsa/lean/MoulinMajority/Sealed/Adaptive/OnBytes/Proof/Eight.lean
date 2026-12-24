import MoulinMajority.Sealed.Adaptive.OnBytes.Process
import MoulinMajority.Proof.ByteGa
import MoulinMajority.Proof.ByteSplit
import MoulinMajority.Adaptive.Static.Proof.Packed.SumThin
/-! # The dither from eight uniform streams has the distribution of the game's dither -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Common
variable {G : Setup}
theorem ditherAt_law (i : Party G) : (unif Eight).map (ditherAt i) = Moulin.Proof.dither (G.roundingRow (G.committee i)) :=
  letI := Bad.of (G := G) ∅
  Byte.dither_law _ (Task.narrow_short (.keygen (G.committee i)))
theorem ditherAt_mem (i : Party G) (s : Eight) : ditherAt i s ∈ (Moulin.Proof.dither (G.roundingRow (G.committee i))).support := by
  rw [← ditherAt_law]; exact (PMF.mem_support_map_iff ..).2 ⟨s, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem ditherAt_onto (i : Party G) {d} (h : d ∈ (Moulin.Proof.dither (G.roundingRow (G.committee i))).support) : ∃ s, ditherAt i s = d := by
  rw [← ditherAt_law] at h; obtain ⟨s, -, e⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨s, e⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
