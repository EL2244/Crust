import Nunatak.Engine.Proof.Bound.Sum
import Nunatak.Engine.Proof.Bound.Fresh
import Nunatak.Engine.Proof.Bound.Clash
import Nunatak.Engine.Proof.Bound.Part
import Nunatak.Engine.Proof.Slips.Key
import Nunatak.Engine.Proof.Slips.Coin
import Nunatak.Engine.Proof.Slips.Dealer
import Nunatak.Engine.Proof.Slips.Signer
/-! # The chance of a slip

Each kind of first slip has its claim, and their sum bounds the chance of a slip. -/
namespace Nunatak.Engine.Bound

/-- **The chance of a slip** is at most `slipBound`. -/
theorem badBound : BadBound := badBound_of_first fun k => by
  cases k
  · exact firstFresh
  · exact firstClash
  · exact Slips.firstSlip_key
  · exact firstPart
  · exact Coin.firstCoin
  · exact Slips.Dealer.firstSlip_dealerRel
  · exact Slips.Signer.firstSlip
end Nunatak.Engine.Bound
