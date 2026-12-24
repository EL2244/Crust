import Rime.Witness.InnerControls.SignSpec
namespace Rime.Ctl
open Classical
theorem same : Same := by
  refine ⟨fun ℓ W g a => ?_, fun ρ W g a => ?_⟩ <;> funext r x s <;> rcases s with ⟨o, _ | ⟨k, _ | c⟩⟩ <;> cases x <;>
    first | rfl | (simp [O.stepWith, Open.step, M.stepWith, Masked.step, Switch.all,
      show ∀ ℓ W g a, O.valuesWith (ℓ := ℓ) (W := W) g a id = Open.values g a from fun _ _ _ _ => rfl] <;> rfl)
theorem hosts : Hosts := fun G T C' => by funext x s; cases x <;> rfl
end Rime.Ctl
