import Refine.GlazeJoined.Statement.Keys
/-! # The dealer's tests at N > T -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Glaze (Words64 strs)
open Glaze.Dealer (KeyIs)

/-- At row 202, 13 of 19, entries takes some recentred key and its thirteen members, with keys toward other parties and a floor above zero. -/
def WideMet : Prop := Words64 → ∀ r f, IsRow r → Plain r.form → Follows r f → r.core.number.val = 202 → ∃ (l : keys.List) (p : _) (A : _), ∃ u M κ,
  Checked l ∧ l.row r.core.number = .ok (some r) ∧ KeyIs p.format p A ∧ entries r l f.check p A (some u) M = .ok κ ∧ outside M ≠ [] ∧
  ∀ i < 2, 0 < floor r 1 (ints r.core.widths.val)[i]!
/-- The keys of members that the dealer takes pass the test on keys of a load. -/
def Parted : Prop := ∀ (r : rows.Row) (M : List glaze.dealer.Member),
  (∀ m ∈ M, Sized r (ids M) m.id.val m.share.val m.rest.val m.pairs.length m.scale.val) → Agree M → ∀ m ∈ M, Apart (strs m.pairs.val) (ids M) m.id.val

end Refine.GlazeJoined
