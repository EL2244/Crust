import Rime.Estimates.Repair.Proof.Identity.Hide
import Rime.Estimates.Repair.Proof.Identity.Make
import Rime.Estimates.Repair.Proof.Identity.Name
import Rime.Estimates.Repair.Proof.Identity.Once
import Rime.Estimates.Repair.Proof.Identity.Plain
import Rime.Estimates.Repair.Proof.Identity.Redraw
import Rime.Estimates.Repair.Proof.Identity.Tie
import Rime.Proof.Identity.Std
namespace Rime.Estimates.Repair.Still.Identity
theorem hop : Hop := fun free => let _ : Spares := ⟨free⟩
  hop_of ties makes names (hides tools) (onces tools) redraws tiesR Identity.standard (plains tools)
end Rime.Estimates.Repair.Still.Identity
