import Refine.ChainFields.Proof.OneSeed
/-! # One seed and one leader for a view: the claims -/
namespace Refine.ChainFields

theorem one_seed : OneSeed := oneSeed

theorem pinned : Pinned := ⟨oneLeader, fun w _ => ⟨bare, releases w⟩⟩

end Refine.ChainFields
