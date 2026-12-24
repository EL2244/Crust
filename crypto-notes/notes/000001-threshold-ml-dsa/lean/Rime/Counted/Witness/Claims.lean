import Rime.Counted.Witness.Proof.Lay
import Rime.Counted.Witness.Proof.Win
import Rime.Proof.Bound.Fit
import Rime.Proof.Tools.All
open Rime.Bound
namespace Rime.Counted.Witness
theorem gained : Gained :=
  ⟨fun q => ⟨pos_counted q, fun _ _ _ _ => le_rfl⟩, fun q d l => ⟨pos_quantum q d l, fun _ _ _ _ => Real.sqrt_nonneg _⟩⟩
theorem claims : Claims :=
  ⟨⟨opened, stocked⟩, ⟨wins, slot⟩, ⟨Rime.tools.meets, gained⟩, ⟨apart, fits⟩, ⟨sites, answers⟩, ⟨lent_fits, gives⟩, sound, back⟩
end Rime.Counted.Witness
