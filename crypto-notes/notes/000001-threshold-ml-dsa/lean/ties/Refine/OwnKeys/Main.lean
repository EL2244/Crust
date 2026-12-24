import Refine.OwnKeys.Proof.Code
import Refine.OwnKeys.Proof.Late
import Refine.OwnKeysHash.Main
/-! # The crate own-key-timelock computes the scheme: top theorems -/
namespace Refine.OwnKeys
variable {N : ℕ} [own_key_timelock.Ext] (k : MlKem) (H : Oracles N)
theorem seal_refines : Seals k H := seals
theorem open_refines : Reads k H := reads
theorem field_refines : Fields k H := fields
theorem announce_refines : Announces k H := announces
theorem table_refines : Tables (N := N) := tables
theorem context_refines : Contexts := contexts
theorem batch_refines : Batches := batches
theorem carried_refines : Carries (N := N) := carries
theorem code_one_verdict : CodeOneVerdict k H := codeOneVerdict
theorem code_decides : CodeDecides k H := codeDecides
theorem code_opens : CodeOpens k H := codeOpens
theorem late_links : LateLinks (N := N) := lateLinks
theorem honest_table : HonestTable (N := N) k := honestTable k
end Refine.OwnKeys
