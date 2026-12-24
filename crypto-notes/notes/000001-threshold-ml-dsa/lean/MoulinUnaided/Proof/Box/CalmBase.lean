import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.Base
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

variable {P : Finset (Party G)}

theorem honest_of (hC : Disjoint P G.C) : P \ G.C = P := Finset.sdiff_eq_self_of_disjoint hC
theorem lead_of_apart (hC : Disjoint P G.C) (ne : P.Nonempty) : ∃ h, lead P = some h ∧ h ∈ P ∧ Least P h := by
  have all := honest_of hC
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 (lead_isSome.2 (all.symm ▸ ne))
  exact ⟨h, e, all ▸ lead_mem e, fun i hi => lead_le e i (all.symm ▸ hi)⟩
end MoulinUnaided.Box.Calm
