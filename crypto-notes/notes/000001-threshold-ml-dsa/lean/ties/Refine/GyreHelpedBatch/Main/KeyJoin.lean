import Refine.GyreHelpedBatch.Proof.KeyJoinMoves
/-! # Top theorems on key generation across parties and on its moves -/
namespace Refine.GyreHelpedBatch

theorem batches : Batches := KeyJoin.batches_hold
theorem agree : Agree := KeyJoin.agree_holds
theorem keyTrue : KeyTrue := KeyJoin.keyTrue_holds
theorem productsTrue : ProductsTrue := KeyJoin.productsTrue_holds
theorem keyMoved : KeyMoved := ⟨KeyJoin.movesBetween_holds, KeyJoin.sendsForms_holds, KeyJoin.sendsLast_holds, KeyJoin.weightsApart_holds⟩
end Refine.GyreHelpedBatch
