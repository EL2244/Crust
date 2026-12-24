import Rime.Estimates.Repair.Proof.KeyGeneration.LateLazy
import Rime.Estimates.Repair.Proof.KeyGeneration.LateSeedTop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Common
theorem lates (tl : Tools) (pl : Places) : Lates := fun G T c C' ld w B v M fit hv hB => by
  have := fit.count
  refine ⟨Shown.hop_seed C' ld tl pl c fit B v M hv hB, ?_⟩
  have a := Shown.hop_cell C' ld tl c fit B v M hv hB
  have b := Shown.cell_le C' ld tl c B
  unfold Hop Near at *
  exact a.trans (by gcongr)
end Rime.Estimates.Repair.Still.Keygen
