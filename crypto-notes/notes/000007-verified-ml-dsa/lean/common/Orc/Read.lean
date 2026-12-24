import Fips.Pack
import Problems.Filter.FilterB
import Game.Answers
/-! Reading back entries of a table. -/
namespace MlDsa.Orc
open MlDsa.Spec Sig.Encode
open Problems (Y bytesOf tab)
open Problems.PF (bytesOf_length bytesOf_getD)

/-! ### Entries -/
theorem getD_tab {α : Type} (f : Nat → α) (a : α) {n k : Nat} (h : k < n) : (tab n f).getD k a = f k := by
  simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
end MlDsa.Orc
