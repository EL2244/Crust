import Rust.Proof.Steps

/-! The functions of kernels::frodo meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem kernels.frodo.Runs.get_spec {T : Type} (coremarkerCopyInst : core.marker.Copy T) (self : fastfrodo.kernels.frodo.Runs T)  :
    fastfrodo.kernels.frodo.Runs.get coremarkerCopyInst self ⦃ r =>
      r = self ⦄ := by
  simp [fastfrodo.kernels.frodo.Runs.get, *]

@[step] theorem kernels.frodo.Squeeze.Insts.CoreCloneClone.clone_spec (self : fastfrodo.kernels.frodo.Squeeze)  :
    fastfrodo.kernels.frodo.Squeeze.Insts.CoreCloneClone.clone self ⦃ r =>
      (vSqueeze r) = (vSqueeze self) ⦄ := by
  simp [fastfrodo.kernels.frodo.Squeeze.Insts.CoreCloneClone.clone, *]

@[step] theorem kernels.frodo.RowsForm.Insts.CoreCloneClone.clone_spec (self : fastfrodo.kernels.frodo.RowsForm)  :
    fastfrodo.kernels.frodo.RowsForm.Insts.CoreCloneClone.clone self ⦃ r =>
      (vRowsForm r) = (vRowsForm self) ⦄ := by
  simp [fastfrodo.kernels.frodo.RowsForm.Insts.CoreCloneClone.clone, *]

@[step] theorem kernels.frodo.ShakeRows.Insts.CoreCloneClone.clone_spec (self : fastfrodo.kernels.frodo.ShakeRows)  :
    fastfrodo.kernels.frodo.ShakeRows.Insts.CoreCloneClone.clone self ⦃ r =>
      (vShakeRows r) = (vShakeRows self) ⦄ := by
  simp [fastfrodo.kernels.frodo.ShakeRows.Insts.CoreCloneClone.clone, *]

@[step] theorem kernels.frodo.Runs.named_spec {T : Type} (coremarkerCopyInst : core.marker.Copy T) (self : fastfrodo.kernels.frodo.Runs T) (variant : T)
    (h1 : variant = self) :
    fastfrodo.kernels.frodo.Runs.named coremarkerCopyInst self variant ⦃ r =>
      r = self ⦄ := by
  simp [fastfrodo.kernels.frodo.Runs.named, *]

@[step] theorem kernels.frodo.Layout.Insts.CoreCloneClone.clone_spec (self : fastfrodo.kernels.frodo.Layout)  :
    fastfrodo.kernels.frodo.Layout.Insts.CoreCloneClone.clone self ⦃ r =>
      (vLayout r) = (vLayout self) ⦄ := by
  simp [fastfrodo.kernels.frodo.Layout.Insts.CoreCloneClone.clone, *]

end FrodoAsm.Verus.Kem
