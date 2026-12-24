import Pingo.Bound.Statement.Terms
import Pingo.Statement.Protocol

/-! # Pingo: the turns that hold a signer -/
namespace Pingo.Bound
open Classical

/-- **The factor in `s_pool`.** On the thirteen rows off the small families, exactly `turns` of the protocol's turns have a given
place among the active ones. On the three other rows the protocol in Lean takes cyclic turns too, and three of them hold a
place, where `turns` is 6, as in code/calc/variants/pingo_terms.py. The listed sets of a small family are not modelled, and no theorem reads this claim. -/
def ActiveTurns : Prop := ∀ Γ : Family, Γ.row ∈ Coin.rows → ∀ j : Place Γ,
  ((Finset.range Γ.turns).filter fun n => Γ.Active n j).card = if Γ.row.key = .family then 3 else turns Γ.row

end Pingo.Bound
