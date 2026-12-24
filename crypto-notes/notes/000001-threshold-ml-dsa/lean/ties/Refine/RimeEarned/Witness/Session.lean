import Refine.RimeEarned.Witness.Masked.Run
import Refine.RimeEarned.Witness.Session.Groups
/-! # Sessions run through a wait to the responses -/
namespace Refine.RimeEarned
open Witness
theorem lawsMet : ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ := ⟨_, Plain.toy, computes toy_sized⟩
theorem sessionRuns : SessionRuns 10 .fixed ∧ SessionRuns 5 .pieces := ⟨runs, Masked.runs⟩
theorem storeMet : StoreMet := ⟨_, Plain.toy, computes toy_sized, @groups_signer (outside _) _ (computes toy_sized)⟩
end Refine.RimeEarned
