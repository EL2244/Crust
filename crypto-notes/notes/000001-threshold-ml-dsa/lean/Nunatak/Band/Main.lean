import Nunatak.Band.Proof.Plan
import Nunatak.Band.Proof.Signs
import Nunatak.Band.Proof.OneLaw.Count
import Nunatak.Band.Proof.Offset
import Nunatak.Band.Proof.Rare
import Nunatak.Band.Proof.Online.Top
import Nunatak.Band.Proof.Online.Inside
import Nunatak.Band.Proof.Fourier
import Nunatak.Band.Proof.Squares
import Nunatak.Band.Proof.Dealer.Top
import Nunatak.Band.Proof.Loss
import Nunatak.Band.Proof.Completes
import Nunatak.Band.Proof.Bound
import Nunatak.Band.Proof.Reduces
import Nunatak.Band.Proof.Small
import Nunatak.Band.Proof.Total
import Nunatak.Band.Proof.FromStart
import Nunatak.Band.Proof.Outputs
import Nunatak.Band.Proof.Opens
import Nunatak.Band.Proof.Rate.Attempt
import Nunatak.Band.Proof.Rate.StockKey
import Nunatak.Band.Proof.OnlineHashes
/-! # Nunatak with no lattice term: the theorems -/
namespace Nunatak.Band

theorem stockPass' : StockPass := stockPass
theorem signs' : Signs := signs
theorem oneLaw' : OneLaw := oneLaw
theorem offset' : Offset := offset
theorem rare' : Rare := rare
theorem unforgeable' : Unforgeable := unforgeable_of oneLaw rare
theorem asks' : Asks := asksOnce
theorem density' : Density := density
theorem moduli' : Moduli := moduli
theorem squares' : Squares := squares
theorem smallDealer' : SmallDealer := smallDealer
theorem smallSigner' : SmallSigner := smallSigner
theorem small' : Small := small
theorem sizes' : Sizes := sizes
theorem standardKey' : StandardKey := standardKey_of unforgeable'
theorem hashes' : Hashes := hashes
theorem assembles' : Protocol.Assembles := Protocol.assembles
theorem completes' : Protocol.Completes := Protocol.completes
theorem canComplete' : Protocol.CanComplete := Protocol.canComplete
theorem attemptsBounded' : Protocol.AttemptsBounded := Protocol.attemptsBounded
theorem reduces' : Protocol.Reduces := Protocol.reduces
theorem protocolUnforgeable' : Protocol.Unforgeable := Protocol.unforgeable_of Protocol.reduces Protocol.attemptsBounded unforgeable'
theorem protocolStandardKey' : Protocol.StandardKey := Protocol.standardKey_of protocolUnforgeable'
theorem uniformLoss' : UniformLoss := (sizes smallSigner smallDealer).2.1
theorem randomExpand' : RandomExpand := (sizes smallSigner smallDealer).2.2
theorem flatPasses' : FlatPasses := flatPasses
theorem attemptPasses' : AttemptPasses := attemptPasses
theorem fromStart' : Protocol.FromStart := Protocol.fromStart
theorem honestRate' : Protocol.HonestRate := Protocol.honestRate_of attemptPasses
theorem sizeMean' : Protocol.SizeMean := Protocol.sizeMean
theorem linearPass' : Protocol.LinearPass := Protocol.linearPass
theorem calmTie' : Protocol.CalmTie := Protocol.calmTie
theorem calmMean' : Protocol.CalmMean := Protocol.calmMean
theorem stockKeyRate' : Protocol.StockKeyRate := Protocol.stockKeyRate
theorem maySign' : Protocol.MaySign := Protocol.maySign
theorem endsOrderly' : Protocol.EndsOrderly := Protocol.endsOrderly
theorem outputs' : Protocol.Outputs := Protocol.outputs
theorem opens' : Protocol.Opens := Protocol.opens
theorem total' : Protocol.Total := Protocol.total_of protocolStandardKey' randomExpand'
theorem stockAsks' : Protocol.StockAsks := Protocol.stockAsks
theorem protocolHashes' : Protocol.Hashes := Protocol.hashes
end Nunatak.Band
