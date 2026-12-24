import Refine.Yedoma.Proof.Batch.FollowWork
import Refine.Yedoma.Proof.Batch.SafeCalls
import Refine.Yedoma.Proof.Layout.Follow
import Refine.Yedoma.Proof.Layout.Whole
import Refine.Yedoma.Proof.Layout.Replies
import Refine.Yedoma.Proof.Layout.RepliesReturn
import Refine.Yedoma.Proof.Deal
import Refine.Yedoma.Proof.Deal.Build
import Refine.Yedoma.Proof.Deal.Played
import Refine.Yedoma.Proof.Pieces
import Refine.Yedoma.Proof.Orders
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Short
/-! # Batches, from the claims on dealings -/
namespace Refine.Yedoma.Proof
open Deal

theorem batchBelow (a : OnLanes) (b : DealPlays) (W : SeedEngine.Words64) : Batch.Below :=
  ⟨W, onProfiles, onCodes, onSets, onShort, onOrders, shapes, a, b, piecesFollow, repliesFollow, layoutFollows_of dealBuilds a onOrders⟩
theorem batchFollows_of (a : OnLanes) (b : DealPlays) : BatchFollows := fun W X => Batch.batchFollows (X := X) (batchBelow a b W) W
theorem watchFollows_of (a : OnLanes) (b : DealPlays) : WatchFollows := fun W X => Batch.watchFollows (X := X) (batchBelow a b W) W
theorem batchReturns_of (a : DealPlayed) : BatchReturns := fun {X} =>
  Batch.batchReturns (X := X) ⟨a, piecesReturn, layoutReturns, repliesReturn⟩
theorem watchReturns_of (a : DealPlayed) : WatchReturns := fun {X} =>
  Batch.watchReturns (X := X) ⟨a, piecesReturn, layoutReturns, repliesReturn⟩
theorem batchReturns : BatchReturns := batchReturns_of dealPlayed
theorem watchReturns : WatchReturns := watchReturns_of dealPlayed
theorem batchFollows : BatchFollows := batchFollows_of onLanes dealPlays
theorem watchFollows : WatchFollows := watchFollows_of onLanes dealPlays

end Refine.Yedoma.Proof
