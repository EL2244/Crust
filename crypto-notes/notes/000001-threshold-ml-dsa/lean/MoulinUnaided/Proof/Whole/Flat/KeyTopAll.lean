import MoulinUnaided.Proof.Whole.Flat.KeyOneNum
import MoulinUnaided.Proof.Whole.Flat.KeyOneTop
import MoulinUnaided.Proof.Whole.Flat.KeyRareTop
import MoulinUnaided.Proof.Whole.Flat.KeySimAll
open MoulinUnaided.Whole.Real
namespace MoulinUnaided.Whole.Lines
open MoulinUnaided.Whole.CrsLayer (RareEven rareEven)
theorem _root_.MoulinUnaided.Whole.Real.Key.claims_of (S : Key.Splits) (rare : RareEven) : Key.Claims :=
  ⟨Key.bound_of S rare, Key.figure_of (Key.bound_of S rare)⟩
theorem Key.keys : Key.Keys := Key.keys_of rareEven Key.splits
theorem _root_.MoulinUnaided.Whole.Real.Key.claims : Key.Claims := Key.claims_of Key.splits rareEven
end MoulinUnaided.Whole.Lines
