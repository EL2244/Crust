import Refine.ChainFields.Proof.Tables
import Refine.ChainFields.Proof.Parts
import Refine.ChainFields.Proof.Votes
import Refine.ChainFields.Proof.Kept
import Refine.ChainFields.Proof.Reaches
/-! # Fields, side certificates, leaders, kept seeds and parts: the claim -/
namespace Refine.ChainFields

theorem refines : Refines := fun w => ⟨fun _ => ⟨sides w, admits, parts_refine w⟩, forms w, records⟩

theorem opened : Tables ∧ (∀ _ : chain_fields.Ext, Reaches) ∧ Genuine := ⟨tables, @reaches, genuine⟩

theorem properties : Signed ∧ Verified ∧ Assembled ∧ Kept ∧ Undone := ⟨signed, verified, assembled, kept_seeds, undone⟩

theorem claim : Claim := ⟨refines, opened.1, opened.2.1, opened.2.2, properties⟩

end Refine.ChainFields
