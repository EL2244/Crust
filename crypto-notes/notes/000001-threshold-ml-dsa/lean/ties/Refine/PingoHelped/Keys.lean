import Refine.PingoHelped.Proof.Whole
import Refine.PingoHelped.Proof.Opened
import Refine.PingoHelped.Proof.Sums
import Refine.PingoHelped.Proof.Rounds
import Refine.PingoHelped.Proof.Reloads
import Refine.PingoHelped.Proof.ThenKeys
import Refine.PingoHelped.Proof.Joins
import Refine.PingoHelped.Proof.Levels
/-! # The tops on plans, the store and key generation

The paragraph Outside of Refine.PingoHelped.Statement holds here too: black_box and ct::open are read as the identity, Drop as no step, the macro emptied! as its vector, and
the allocator never refuses. -/
namespace Refine.PingoHelped
theorem planning : Planning := ⟨tables, builds, readsPlan, oneHead, listed, covers, levels⟩
theorem stored : Stored := ⟨records, glues, placing, opens, approves, stores⟩
theorem keying : Keying := ⟨Kg.heads, Kg.loads, Kg.generates, Kg.relays⟩
theorem rounds : Sums ∧ Forwards ∧ Finishes ∧ Cancels ∧ Joins := ⟨sums, forwards, finishes, cancels, joins⟩
theorem reloading : Reloads ∧ ThenKeys := ⟨reloads, then_keys⟩
theorem composed : Composes := composes
theorem opened : Families ∧ Desks ∧ Accepted := ⟨families, desks, accepted⟩
end Refine.PingoHelped
