import Refine.Ogive.Statement.Rows
import Refine.Ogive.Proof.Sets.Steer
import Refine.Ogive.Proof.Sets.Signer
/-! # Rows and the calls that read a value -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
variable [X : ogive.Ext]

theorem rows_claims : RowClaims where
  find := find_spec
  row x ρ h := ⟨(spec_ok _).2 h.fields.1, (spec_ok _).2 h.2.1, on_grid_spec h, by rw [row_clone]; exact (spec_ok _).2 rfl⟩
  group x g h := ⟨(spec_ok _).2 (by rw [deref_val]; exact h.names.2.2.2.1), (spec_ok _).2 h.names.2.1, (spec_ok _).2 h.names.1,
    (spec_ok _).2 h.terms.form, (spec_ok _).2 h.terms.row, (spec_ok _).2 (by simpa using h.terms.T), serves_spec h.terms⟩
  signer x s h := ⟨(spec_ok _).2 h.group, (spec_ok _).2 h.party.1⟩
end Refine.Ogive
