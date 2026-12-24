import Nunatak.Engine.Proof.Check.Complete
import Nunatak.Engine.Proof.Check.Sound
import Nunatak.Engine.Proof.Check.HidesTop
import Nunatak.Engine.Proof.Check.HidesTwo
import Nunatak.Engine.Proof.Check.Changed
import Nunatak.Engine.Proof.Check.After
import Nunatak.Engine.Proof.Check.FsTop
import Nunatak.Engine.Proof.Check.Dealer
import Nunatak.Engine.Proof.Bound.Fresh
import Nunatak.Engine.Proof.Bound.Clash
import Nunatak.Engine.Proof.Slips.Coin
import Nunatak.Engine.Proof.Slips.Dealer
import Nunatak.Engine.Proof.Slips.Key
import Nunatak.Engine.Proof.Wire.Top
import Nunatak.Engine.Proof.Wire.Join
import Nunatak.Engine.Proof.Delivers.Top
import Nunatak.Engine.Proof.Slips.Signer
import Nunatak.Engine.Proof.Labels.Top
import Nunatak.Engine.Proof.Labels.WireTop
import Nunatak.Engine.Proof.Labels.Closed
import Nunatak.Engine.Proof.Labels.OneKey
import Nunatak.Engine.Proof.Bound.All
import Nunatak.Engine.Proof.AssembleCore
import Nunatak.Engine.Proof.Join
import Nunatak.Main
import Nunatak.Engine.Witness.Reaches
import Nunatak.Engine.Witness.WireRuns
import Nunatak.Engine.Proof.Adder.Relations
import Nunatak.Engine.Proof.Adder.Host
import Nunatak.Engine.Proof.Adder.Sim
import Nunatak.Engine.Proof.Adder.Lies
import Nunatak.Engine.Statement.Sim
/-! # Nunatak's preprocessing engine: the theorems

The claims of the engine, all proved:

* the whole engine: the core of the simulation (`Core`), `Realizes`, `Unforgeable` and `StrongUnforgeable` of `Statement.Sim`
  (the engine's real game against ideal preprocessing, joined with signing's claims of `Nunatak.Main`), the same over
  the byte link of the honest signers (`Statement.Wire`), under KMAC for the design's records (`Statement.Labels`), and
  with all terms joined in one claim (`Statement.Closed`);
* the chance of a slip (`Statement.Bound`: each kind's first slip, and `BadBound`);
* the distributed check (`Statement.Check`, Fiat-Shamir in `Statement.CheckFs`, the dealer's proof in `Statement.CheckEngine`)
  and the dealt adder with its relations (`Statement.Adder`);
* the engine's completeness with its controls (`Statement.Delivers`, `Statement.Beside` and `Statement.Attempts`), and over the
  byte link with the design's layout of a body (`Statement.Carried` and `Statement.Layout`). -/
namespace Nunatak.Engine

theorem checkComplete' : Check.Complete := Check.complete
theorem checkSound' : Check.Sound := Check.sound
theorem checkRoundByRound' : Check.RoundByRound := Check.roundByRound
theorem checkLevelReads' : Check.LevelReads := Check.levelReads
theorem checkHidesFromOne' : Check.HidesFromOne := Check.hidesFromOne
theorem checkHidesFromTwo' : Check.HidesFromTwo := Check.hidesFromTwo
theorem checkHidesFromTwoFirst' : Check.HidesFromTwoFirst := Check.hidesFromTwoFirst
theorem checkPairUniform' : Check.PairUniform := Check.pairUniform
theorem checkChangedPair' : Check.ChangedPair := Check.changedPair
theorem checkShiftExact' : Check.ShiftExact := Check.shiftExact
theorem checkStepsAfter' : Check.StepsAfter := Check.stepsAfter
theorem checkFiatShamir' : Check.FiatShamir := Check.fiatShamir
theorem dealerHides' : DealerHides := dealerHides
theorem firstSlipFresh' : FirstSlip .fresh := Bound.firstFresh
theorem firstSlipClash' : FirstSlip .clash := Bound.firstClash
theorem firstSlipKey' : FirstSlip .key := Slips.firstSlip_key
theorem firstSlipCoin' : FirstSlip .coin := Coin.firstCoin
theorem firstSlipDealerRel' : FirstSlip .dealerRel := Slips.Dealer.firstSlip_dealerRel
theorem firstSlipSignerRel' : FirstSlip .signerRel := Slips.Signer.firstSlip
theorem firstSlipPart' : FirstSlip .part := Bound.firstPart
theorem badBound' : BadBound := Bound.badBound
theorem core' : Core := Assemble.core
theorem realizes' : Realizes := realizes_of Assemble.core
theorem unforgeable' : Unforgeable := unforgeable_of realizes' Nunatak.protocolUnforgeable'
theorem strongUnforgeable' : StrongUnforgeable := strongUnforgeable_of realizes' Nunatak.protocolStrongUnforgeable'
theorem wireJoined' : Wire.Joined := Wire.joined_of Assemble.core
theorem wireBounded' : Wire.Bounded := Wire.bounded_of wireJoined' badBound'
theorem wireUnforgeable' : Wire.Unforgeable := Wire.unforgeable_of wireJoined' Nunatak.protocolUnforgeable'
theorem wireStrongUnforgeable' : Wire.StrongUnforgeable :=
  Wire.strongUnforgeable_of wireJoined' Nunatak.protocolStrongUnforgeable'
theorem realizesKmac' : Labels.RealizesKmac := Labels.realizesKmac_of realizes'
theorem boundedKmac' : Labels.BoundedKmac := Labels.boundedKmac_of wireBounded'
theorem unforgeableKmac' : Labels.UnforgeableKmac := Labels.unforgeableKmac_of boundedKmac' Nunatak.protocolUnforgeable65'
theorem strongUnforgeableKmac' : Labels.StrongUnforgeableKmac :=
  Labels.strongUnforgeableKmac_of boundedKmac' Nunatak.protocolStrongUnforgeable65'
theorem kmacOneTerm' : Labels.OneTerm := Labels.oneTerm
theorem stockQueries' : Labels.Queries := Labels.queries_of Nunatak.asks' Nunatak.protocolAttemptsBounded'
theorem honestReaches' : Reaches.HonestReaches := Reaches.honestReaches
theorem reachesUnderShake' : Reaches.ReachesUnderShake := Reaches.reachesUnderShake
theorem layoutMeets' : Wire.Layout.Meets := Wire.Layout.meets
theorem layoutCanonical' : Wire.Layout.Canonical := Wire.Layout.canonical
theorem layoutPrefixFree' : Wire.Layout.PrefixFree := Wire.Layout.prefixFree
theorem layoutEndReads' : Wire.Layout.EndReads := Wire.Layout.endReads
theorem layoutEndsMeet' : Wire.Layout.EndsMeet := Wire.Layout.endsMeet
theorem layoutTakenFits' : Wire.Layout.TakenFits := Wire.Layout.takenFits
theorem layoutNeeds' : Wire.Layout.Needs := Wire.Layout.needs
theorem layoutAtDesign' : Wire.Layout.AtDesign := Wire.Layout.atDesign
theorem wireDelivers' : Wire.Carried.Delivers := Wire.Carried.delivers
theorem wireChangedRefused' : Wire.Carried.ChangedRefused := Wire.Carried.changedRefused
theorem wireChangedLaterRefused' : Wire.Carried.ChangedLaterRefused := Wire.Carried.changedLaterRefused
theorem wireBesideDelivers' : Wire.Carried.BesideDelivers := Wire.Carried.besideDelivers
theorem wireSignsOverBytes' : Wire.Carried.SignsOverBytes := Wire.Carried.signsOverBytes
theorem wirePremiseHolds' : Wire.Carried.PremiseHolds := Wire.Carried.premiseHolds
theorem wireNeverSigns' : Wire.Carried.NeverSigns := Wire.Carried.neverSigns
theorem wireRunsAreGames' : Wire.Carried.RunsAreGames := Wire.Carried.runsAreGames
theorem wireRunsArePlays' : Wire.Carried.RunsArePlays := Wire.Carried.runsArePlays
theorem wireReaches' : Wire.Carried.Reaches := Wire.Carried.reaches
theorem wireReachesAtLayout' : Wire.Carried.AtLayout := Wire.Carried.atLayout
theorem labelled' : Labels.Labelled := Labels.labelled
theorem wireLabelled' : Labels.WireLabelled := Labels.wireLabelled
theorem wireRealizes' : Wire.Realizes := Wire.realizes
theorem wirePasses' : Wire.Passes := Wire.passes
theorem delivers' : Delivery.Delivers := Delivery.delivers_holds
theorem deliversFirst' : Delivery.DeliversFirst := Delivery.deliversFirst_holds
theorem deliversInTurn' : Delivery.DeliversInTurn := Delivery.deliversInTurn_holds
theorem deliversAndSigns' : Delivery.DeliversAndSigns := Delivery.deliversAndSigns_holds
theorem falseBitFailsOrSlips' : Delivery.FalseBitFailsOrSlips := Delivery.falseBitFailsOrSlips_holds
theorem zeroDelivers' : Delivery.ZeroDelivers := Delivery.zeroDelivers_holds
theorem falseBitTaken' : Delivery.FalseBitTaken := Delivery.falseBitTaken_holds
theorem falseBitRefused' : Delivery.FalseBitRefused := Delivery.falseBitRefused_holds
theorem besideDelivers' : Delivery.BesideDelivers := Delivery.besideDelivers_holds
theorem falseHalfRefused' : Delivery.FalseHalfRefused := Delivery.falseHalfRefused_holds
theorem falseCoinRefused' : Delivery.FalseCoinRefused := Delivery.falseCoinRefused_holds
theorem falseEndRefused' : Delivery.FalseEndRefused := Delivery.falseEndRefused_holds
theorem signingKeeps' : Delivery.SigningKeeps := Delivery.signingKeeps_holds
theorem sessionSigns' : Delivery.SessionSigns := Delivery.sessionSigns_holds
theorem sessionKeeps' : Delivery.SessionKeeps := Delivery.sessionKeeps_holds
theorem batchSigns' : Delivery.BatchSigns := Delivery.batchSigns_holds
theorem signsOften' : Delivery.SignsOften := Delivery.signsOften_holds
theorem adderShapes' : Adder.Shapes := Adder.shapes
theorem adderHonestHolds' : Adder.HonestHolds := Adder.honestHolds
theorem adderDealerFixed' : Adder.DealerFixed := Adder.dealerFixed
theorem adderSignerFixed' : Adder.SignerFixed := Adder.signerFixed
theorem adderRelRounds' : Adder.RelRounds := Adder.relRounds
theorem adderRelDesign' : Adder.RelDesign := Adder.relDesign
theorem adderCutReal' : Adder.CutReal := Adder.cutReal
theorem adderCutSame' : Adder.CutSame := Adder.cutSame
theorem adderCutHides' : Adder.CutHides := Adder.cutHides
theorem adderCutSim' : Adder.CutSim := Adder.cutSim
theorem adderSimSame' : Adder.SimSame := Adder.simSame
theorem adderLieHides' : Adder.LieHides := Adder.lieHides
theorem adderUniform' : Adder.Uniform := Adder.uniform
end Nunatak.Engine
