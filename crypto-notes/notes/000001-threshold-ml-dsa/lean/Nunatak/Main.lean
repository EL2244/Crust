import Nunatak.Proof.Completes
import Nunatak.Proof.Cover
import Nunatak.Proof.Signs.Pass
import Nunatak.Proof.OneLaw.Count
import Nunatak.Proof.Hides
import Nunatak.Proof.Asks
import Nunatak.Proof.Widens
import Nunatak.Proof.Rare
import Nunatak.Proof.Detach.Main
import Nunatak.Proof.WrappedMask
import Nunatak.Proof.Widened
import Nunatak.Proof.StrongMask.Top
import Nunatak.Proof.Near.Phase
import Nunatak.Proof.Adder.Correct
import Nunatak.Proof.Adder.Rounds
import Nunatak.Proof.Adder.Fresh
import Nunatak.Proof.Adder.Count
import Nunatak.Proof.Protocol.Reduces
import Nunatak.Proof.Protocol.Bound
import Nunatak.Proof.ProtocolWidened
import Nunatak.Proof.Rate.StockKey
/-! # Two of three on a dealt carry: the theorems -/
namespace Nunatak

theorem covers' : Covers := covers
theorem stockPass' : StockPass := stockPass
theorem signs' : Signs := signs
theorem oneLaw' : OneLaw := oneLaw_of_covers covers
theorem hides' : Hides := hides
theorem uniformView' : UniformView := uniformView
theorem asks' : Asks := asks
theorem widens' : Widens := widens
theorem rare' : Rare := rare
theorem unforgeable' : Unforgeable := unforgeable_of (detachPhase_of hides) (maskPhase' (oneLaw_of_covers covers) uniformView)
theorem unforgeable65' : Unforgeable65 := unforgeable65_of unforgeable'
theorem strongUnforgeable' : StrongUnforgeable := strongUnforgeable_of (strongDetachPhase_of hides) nearPhase (strongMaskPhase (oneLaw_of_covers covers) uniformView)
theorem strongUnforgeable65' : StrongUnforgeable65 := strongUnforgeable65_of strongUnforgeable'
theorem adderCorrect' : Adder.Correct := Adder.correct
theorem adderRounds' : Adder.Rounds := Adder.rounds
theorem adderDesign' : Adder.Design := Adder.design
theorem adderFresh' : Adder.Fresh := Adder.fresh
theorem adderHides' : Adder.Hides := Adder.hides
theorem adderCount' : Adder.Count := Adder.count
theorem split' : Split := split
theorem adderMasked' : Adder.Masked := Adder.masked
theorem completes' : Protocol.Completes := Protocol.completes
theorem canComplete' : Protocol.CanComplete := Protocol.canComplete
theorem designMac' : Protocol.DesignMac := Protocol.designMac
theorem protocolReduces' : Protocol.Reduces := Protocol.reduces
theorem protocolAttemptsBounded' : Protocol.AttemptsBounded := Protocol.attemptsBounded
theorem protocolUnforgeable' : Protocol.Unforgeable := Protocol.unforgeable_of Protocol.reduces Protocol.attemptsBounded unforgeable'
theorem protocolStrongUnforgeable' : Protocol.StrongUnforgeable := Protocol.strongUnforgeable_of Protocol.reduces Protocol.attemptsBounded strongUnforgeable'
theorem protocolUnforgeable65' : Protocol.Unforgeable65 := Protocol.unforgeable65_of protocolUnforgeable'
theorem protocolStrongUnforgeable65' : Protocol.StrongUnforgeable65 := Protocol.strongUnforgeable65_of protocolStrongUnforgeable'
theorem canSign' : Protocol.CanSign := Protocol.canSign
theorem fromStart' : Protocol.FromStart := Protocol.fromStart
theorem maySign' : Protocol.MaySign := Protocol.maySign
theorem endsOrderly' : Protocol.EndsOrderly := Protocol.endsOrderly
theorem honestRate' : Protocol.HonestRate := Protocol.honestRate
theorem coarseSmall' : Protocol.CoarseSmall := Protocol.coarseSmall
theorem repeats' : Protocol.Repeats := Protocol.repeats
theorem gameRate' : Protocol.GameRate := Protocol.gameRate
theorem gameRepeats' : Protocol.GameRepeats := Protocol.gameRepeats
theorem tableRate' : Protocol.TableRate := Protocol.tableRate
theorem stockKeyRate' : Protocol.StockKeyRate := Protocol.stockKeyRate
end Nunatak
