import Sylvanite.Proof.Impl.Tokens.Lists
/-!
A witness for the lists of a publisher (`Keys.updated` in Spec/Tokens/Lists.lean).
-/
namespace Sylvanite.Headline
open Tok Impl.Tok

/-- Two versions are read, and a key is selected from both. -/
theorem tokens_lists_witness : ∃ h d d' n e, (Keys.updated 604800#u64 0x5303#u16 0 0 86400).Reached h ∧ d ≠ d' ∧
    (∀ x ∈ [d, d'], (Keys.updated 604800#u64 0x5303#u16 0 0 86400).Read h x n.val ∧
      Keys.picks x 0x5303#u16 n = .ok (some e)) := two_read

end Sylvanite.Headline
