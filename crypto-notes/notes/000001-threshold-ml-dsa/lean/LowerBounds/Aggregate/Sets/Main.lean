import LowerBounds.Aggregate.Sets.Proof.Late
import LowerBounds.Aggregate.Sets.Proof.Game
import LowerBounds.Aggregate.Sets.Proof.Chosen
/-! # Top theorems on signer sets -/
namespace LowerBounds.Aggregate.Sets

theorem late : Late := late_holds
theorem numbers : Numbers := numbers_hold
theorem tied : Tied := tied_holds
theorem cheap : Cheap := cheap_holds
theorem inGame : InGame := inGame_holds
theorem chosen : Chosen := chosen_holds
theorem chosenNumbers : ChosenNumbers := chosenNumbers_hold
end LowerBounds.Aggregate.Sets
