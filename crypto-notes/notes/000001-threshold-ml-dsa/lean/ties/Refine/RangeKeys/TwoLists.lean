import Refine.RangeKeys.Proof.TwoLists
/-! # The crate range-keys: a collision of the fixed hash fails a link -/
namespace Refine.RangeKeys.Main

theorem twoLists : Witness.TwoLists ∧ Witness.ReadyMet := ⟨Witness.twoLists, Witness.readyMet⟩

end Refine.RangeKeys.Main
