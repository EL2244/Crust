import Refine.Digest.Statement

/-! # The accessor of a matrix

It takes no index, and gives all entries at once. -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest

/-- The call gives the 36 entries. Place 2 t + c holds entry (t, c), and these places are the numbers below 36. -/
def EntryAt : Prop :=
  (∀ m G, HoldsMatrix m G → matrix.KeyMatrix.impl.entries m ⦃ a => ∀ (t : Row) (c : Fin 2),
    Reduced a.val[2 * t.number + c.val]! ∧ poly a.val[2 * t.number + c.val]! = G t c ⦄) ∧
  ∀ i, i < 36 ↔ ∃ (t : Row) (c : Fin 2), i = 2 * t.number + c.val

end Refine.Digest
