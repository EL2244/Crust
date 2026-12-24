import Refine.Frazil.Proof.Batch.Layout
import Refine.Frazil.Proof.Batch.Step
import Refine.Frazil.Proof.Batch.Made
import Refine.Frazil.Proof.Batch.Values
/-! # The claims on batches hold -/
namespace Refine.Frazil.Batch.Proof
open frazil
variable [X : Ext]

omit X in
theorem layouts_holds : Layouts := Batch.layouts_holds
theorem starts_holds : Starts := Batch.starts_holds
theorem steps_holds : Steps := Batch.steps_holds
omit X in
theorem loosened {sh : key.Share} (h : FitShare sh) : ShareOn Loose sh :=
  ⟨⟨h.group.row.toLoose, h.group.t, h.group.pk, h.group.tr, h.group.matrix, h.group.spare⟩, h.me, h.vectors⟩
omit X in
theorem forms_holds : Forms := Batch.forms_holds
theorem finishes_holds : Finishes := Batch.finishes_holds
omit X in
theorem values_holds : Values := Batch.values_holds

end Refine.Frazil.Batch.Proof
