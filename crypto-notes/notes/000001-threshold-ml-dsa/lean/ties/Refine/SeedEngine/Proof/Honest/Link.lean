import Refine.SeedEngine.Proof.Honest.LinkGap
/-! # The link is joined to its model -/
namespace Refine.SeedEngine.Batch.Proof

theorem rowsAccept_holds : RowsAccept := Joined.rowsAccept
theorem productSlack_holds : ProductSlack := Joined.productSlack
theorem honestRows_holds : HonestRows := Joined.honestRows
theorem gapError_holds : GapError := Joined.gapError
theorem gapZero_holds : GapZero := Joined.gapZero
theorem linkShares_holds : LinkShares := Joined.linkShares
theorem linkJoined_holds : LinkJoined :=
  ⟨rowsAccept_holds, productSlack_holds, honestRows_holds, gapError_holds, gapZero_holds, linkShares_holds⟩

end Refine.SeedEngine.Batch.Proof
