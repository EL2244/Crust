import Refine.GlazeJoined.Statement.Values
import Glaze.Statement.Verifiers
/-! # The places whose proofs a signer tests are those of the model -/
namespace Refine.GlazeJoined

/-- **The T - 1 places before a member.** In a set of n members, T or more, the places that the text lists for a member are the members before it in the model.
The list has T - 1 entries and not the member's own, and if fewer than T members cheat, an honest member tests the proof of each cheater. -/
def Covers : Prop := ∀ (n T : ℕ) [NeZero n], 1 ≤ T → T ≤ n →
  (∀ i j : ZMod n, j.val ∈ verified i.val n T ↔ j ∈ _root_.Glaze.before (T - 1) i) ∧
  (∀ i : ZMod n, (verified i.val n T).length = T - 1 ∧ i.val ∉ verified i.val n T) ∧
  ∀ C : Finset (ZMod n), C.card < T → ∀ j ∈ C, ∃ i ∉ C, j.val ∈ verified i.val n T

end Refine.GlazeJoined
