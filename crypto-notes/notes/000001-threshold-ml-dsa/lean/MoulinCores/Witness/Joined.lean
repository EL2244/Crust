import MoulinCores.Statement.Joined
import MoulinCores.Witness.SampledRows
import MoulinCores.Witness.Wire.Tags

/-! # The premises of the joined bounds hold together at two rows -/
noncomputable section
namespace MoulinCores.Witness
open Wire Finset

/-- Rings do not read the widths of the noise. -/
def widened {p : Profile} (d : ℝ × ℝ) (R : Rings p) : Rings { p with dev := d } := { R with }

/-- **At the caps, both rows with their chains meet the premises on messages,** the first of the second kind and the other of the first kind. -/
theorem joined_met : let N : Counts := ⟨2 ^ 67, 2 ^ 65⟩
    (let d : Chains := ⟨(10, 131015505), (2, 30)⟩; let p := { inRuns with dev := d.dev }
      d.Serve p N ∧ ∃ R : Rings p, R.Ok (bits 252)) ∧
    let d : Chains := ⟨(11, 183952503), (3, 81)⟩; let p := { alone with dev := d.dev }
      d.Serve p N ∧ ∃ R : Rings p, First.Ok R (fun _ => univ) (bits 252) := by
  have a := chains_met (alone, ⟨(11, 183952503), (3, 81)⟩) (by simp)
  have b := chains_met (inRuns, ⟨(10, 131015505), (2, 30)⟩) (by simp)
  obtain ⟨R, r, -⟩ := Wire.Witness.inRuns_rings.1.2.1
  obtain ⟨R', r', -⟩ := Wire.Witness.alone_rings.2.1
  exact ⟨⟨⟨b.2, b.1, rfl, le_rfl, le_rfl⟩, widened _ R, { r with }⟩, ⟨a.2, a.1, rfl, le_rfl, le_rfl⟩, widened _ R', { r' with }⟩

end MoulinCores.Witness
