import CorrelatedParts.Proof.Tables.RowsA
import CorrelatedParts.Proof.Tables.RowsB
/-! # The claims on all rows -/
namespace CorrelatedParts.Tables

theorem holds : ∀ r ∈ rows, Holds r := by
  simp only [rows, List.forall_mem_cons]
  exact ⟨row5of9Holds, row7of13Holds, row9of17Holds, row13of25Holds, row7of10Holds, row11of15Holds, row13of19Holds, row17of25Holds, List.forall_mem_nil _⟩
theorem tables : CorrelatedParts.Tables := fun r hr =>
  let ⟨p, _, _, a, F⟩ := holds r hr
  ⟨p, fun g hg => let ⟨⟨G, b, c⟩, _⟩ := F g hg; ⟨G, b.trans (ENNReal.ofReal_le_ofReal a), c⟩⟩
theorem lost : Lost := fun r hr g hg => let ⟨_, ξ, z, _, F⟩ := holds r hr; let ⟨⟨G, b, c⟩, d⟩ := F g hg; ⟨G, ξ, _, z, by positivity, b, c, d⟩
end CorrelatedParts.Tables
