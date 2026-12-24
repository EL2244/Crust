import Refine.GlazeJoined.Statement.Keys
/-! # Witnesses for the passing branches of Statement/Keys -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Glaze (Words64)
open Glaze.Dealer (KeyIs)

/-- At each row in the plain kind and under each name, some entry on a list that passes CheckList passes checked, and off groups it passes load. -/
def LoadsMet : Prop := Words64 → ∀ r f (g : Std.Array U8 64#usize), IsRow r → Plain r.form → Follows r f → ∃ (l : keys.List) (e : keys.Entry), ∃ κ,
  Checked l ∧ l.row e.row = .ok (some r) ∧ loaded r l f.check (bytes g.val) e False = .ok κ ∧ (groupSize r = 0 → loaded r l f.check (bytes g.val) e True = .ok κ)
/-- At row 207, entries takes some key and its five members. -/
def EntriesMet : Prop := Words64 → ∀ r f, IsRow r → Plain r.form → Follows r f → r.core.number.val = 207 → ∃ (l : keys.List) (p : _) (A : _), ∃ M κ,
  Checked l ∧ l.row r.core.number = .ok (some r) ∧ KeyIs p.format p A ∧ entries r l f.check p A none M = .ok κ

end Refine.GlazeJoined
