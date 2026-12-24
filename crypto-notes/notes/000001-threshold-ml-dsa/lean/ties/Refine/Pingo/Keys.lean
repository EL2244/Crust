import Refine.Pingo.Proof.Keys
import Refine.Pingo.Proof.ThenKeys
import Refine.Pingo.Proof.Store.Table
import Refine.Pingo.Proof.Reloads
import Refine.Pingo.Proof.Rounds
import Refine.Pingo.Proof.Glue
import Refine.Pingo.Proof.Whole
/-! # The tops on key generation and the key -/
namespace Refine.Pingo
theorem keyCheck : KeyCheck := ⟨shapes, roomy⟩
theorem stored : Stored := ⟨tabulates, records, stores⟩
theorem keying : Keying := ⟨loads, generates, heads⟩
theorem reloading : Reloads ∧ ThenKeys := ⟨reloads, then_keys⟩
theorem rounds : OneList ∧ BindsSd ∧ Finishes ∧ Cancels := ⟨one_list, binds_sd, finishes, cancels⟩
theorem glued : Glues := glues
theorem composed : Composes ∧ SameParts := ⟨composes, same_parts⟩
theorem feeds : Feeds := feeds_code
end Refine.Pingo
