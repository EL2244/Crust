import MoulinTables.Statement
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Mean
import MoulinTables.Proof.Spread
import MoulinTables.Proof.TableBounds
import MoulinTables.Proof.Honest.Format
import MoulinTables.Proof.Honest.Run
import MoulinTables.Proof.Honest.May
import MoulinTables.Proof.Honest.Pass
import MoulinTables.Proof.Two.Whole
import MoulinTables.Proof.Two.Calls
import MoulinTables.Proof.Two.Figures
import MoulinTables.Proof.Two.Use.Run
import MoulinTables.Proof.Whole
import MoulinTables.Proof.Use.Once
import MoulinTables.Proof.Honest.Rate
import MoulinCores.Proof.Matrices
import MoulinTables.Proof.Two.Honest.Run
import MoulinTables.Proof.Two.Honest.May
import MoulinTables.Proof.Two.Honest.Pass
import MoulinTables.Proof.Two.Honest.Rate
import MoulinTables.Proof.Keys.Sum
import MoulinTables.Proof.Lattices
import MoulinTables.Proof.Keys.Lifts
import MoulinTables.Proof.KeyValues
import MoulinTables.Proof.Sampled.Chains
import MoulinTables.Proof.Sampled.Games
import MoulinTables.Proof.Wire.Whole
import MoulinTables.Proof.Sampled.Wire
import MoulinTables.Proof.Engine.Circuits
import MoulinTables.Proof.Two.Wire.Whole
import MoulinTables.Proof.Two.Sampled.Wire
import MoulinTables.Proof.Engine.Whole
import MoulinTables.Proof.Engine.Deployed
import MoulinTables.Proof.Two.Engine.Circuits
import MoulinTables.Proof.Two.Engine.Whole
import MoulinTables.Proof.Two.Engine.Deployed
import MoulinTables.Proof.Engine.Specified.Done
import MoulinTables.Proof.Two.Engine.Specified.Done
import MoulinTables.Proof.Engine.Specified.Pieces
import MoulinTables.Proof.Engine.Opened.Solvers
import MoulinTables.Proof.Engine.Digest.Solvers
import MoulinTables.Proof.Engine.Layer.Done
import MoulinTables.Proof.Two.Engine.Layer.Done
import MoulinTables.Proof.Engine.Digest.Three.Done
import MoulinTables.Proof.Two.Engine.Digest.Done
import MoulinTables.Proof.Engine.Digest.Sum

/-! # Frazil: the theorems -/
namespace MoulinTables.Main

theorem totals : Totals := MoulinTables.totals
theorem coinTail : CoinTail := MoulinTables.coinTail
theorem shifts : Shifts := MoulinTables.shifts
theorem knownErrors : KnownErrors := MoulinTables.knownErrors
theorem verdict : Verdict := MoulinTables.verdict coinTail knownErrors
theorem meanExcess : MeanExcess := MoulinTables.meanExcess
theorem mostSpread : MostSpread := MoulinTables.mostSpread
theorem tableBounds : TableBounds := MoulinTables.tableBounds
theorem completes : Completes := MoulinTables.completes
theorem signsWhen : SignsWhen := MoulinTables.signsWhen
theorem maySign : MaySign := MoulinTables.maySign verdict knownErrors shifts
theorem passRate : PassRate := passRate_of verdict knownErrors shifts tableBounds
theorem knownErrorsTwo : Two.KnownErrors := Two.knownErrors
theorem verdictTwo : Two.Verdict := Two.verdict coinTail
theorem oneUseTwo : Two.OneUse := Two.oneUse
theorem forgerCallsTwo : Two.ForgerCalls := Two.forgerCalls
theorem unforgeable : Unforgeable := unforgeable_of tableBounds shifts verdict knownErrors
theorem inNumbers : InNumbers := MoulinTables.inNumbers unforgeable
theorem forgerCalls : ForgerCalls := MoulinTables.forgerCalls
theorem oneUse : OneUse := MoulinTables.oneUse
theorem rate : Rate := MoulinTables.rate
theorem unforgeableTwo : Two.Unforgeable := Two.unforgeable_of mostSpread MoulinCores.goodMatrices tableBounds shifts knownErrorsTwo verdictTwo
theorem inNumbersTwo : Two.InNumbers := Two.inNumbers unforgeableTwo
theorem signsWhenTwo : Two.SignsWhen := Two.signsWhen
theorem maySignTwo : Two.MaySign := Two.maySign verdictTwo knownErrorsTwo shifts
theorem passRateTwo : Two.PassRate := Two.passRate verdictTwo knownErrorsTwo shifts tableBounds
theorem rateTwo : Two.Rate := Two.rate_of passRateTwo
theorem eachKey : EachKey := MoulinTables.eachKey
theorem unforgeableKeyed : UnforgeableKeyed := MoulinTables.unforgeableKeyed unforgeable inNumbers unforgeableTwo inNumbersTwo
theorem toLattices : ToLattices := MoulinTables.toLattices inNumbers inNumbersTwo
theorem anyGains : AnyGains := MoulinTables.anyGains tableBounds shifts verdict knownErrors knownErrorsTwo verdictTwo
theorem quantumBound : QuantumBound := MoulinTables.quantumBound anyGains
theorem quantumNumbers : QuantumNumbers := MoulinTables.quantumNumbers quantumBound
theorem quantumHosts : QuantumHosts := MoulinTables.quantumHosts
theorem quantumKeyed : QuantumKeyed := MoulinTables.quantumKeyed anyGains
theorem trits : Trits := MoulinTables.trits
theorem keyMove : KeyMove := MoulinTables.keyMove
theorem maskedTest : MaskedTest := MoulinTables.maskedTest
theorem keyMasks : Masks := MoulinTables.keyMasks
theorem keyRatio : KeyRatio := MoulinTables.keyRatio
theorem chainNoise : Noise := MoulinTables.chainNoise
theorem chainsExist : ChainsExist := MoulinTables.chainsExist
theorem shownKey : Shown := MoulinTables.shown keyRatio
theorem exactNoise : Exactly := MoulinTables.exactly
theorem joinedNumbers : JoinedNumbers := MoulinTables.joinedNumbers shownKey chainNoise inNumbers
theorem joinedTwo : Two.JoinedNumbers := Two.joinedNumbers keyRatio chainNoise inNumbersTwo
theorem translates : Wire.Translates := Wire.translates
theorem translatorCalls : Wire.TranslatorCalls := Wire.translatorCalls
theorem onMessages : Wire.UnforgeableOnMessages := Wire.onMessages unforgeable
theorem numbersOnMessages : Wire.NumbersOnMessages := Wire.numbersOnMessages inNumbers
theorem shownTwo : Two.Shown := Two.shown keyRatio
theorem shownOnMessages : Wire.Shown := Wire.shown keyRatio
theorem joinedOnMessages : Wire.JoinedNumbers := Wire.joinedNumbers keyRatio chainNoise numbersOnMessages
theorem circuitsCounted : Run.CircuitsCounted := Run.circuitsCounted
theorem translatorCallsTwo : Two.Wire.TranslatorCalls := Two.Wire.translatorCalls
theorem translatesTwo : Two.Wire.Translates := Two.Wire.translates
theorem onMessagesTwo : Two.Wire.UnforgeableOnMessages := Two.Wire.onMessages unforgeableTwo
theorem numbersOnMessagesTwo : Two.Wire.NumbersOnMessages := Two.Wire.numbersOnMessages inNumbersTwo
theorem shownOnMessagesTwo : Two.Wire.Shown := Two.Wire.shown keyRatio
theorem joinedOnMessagesTwo : Two.Wire.JoinedNumbers := Two.Wire.joinedNumbers keyRatio chainNoise numbersOnMessagesTwo
theorem programGood : Run.ProgramGood := Run.programGood
theorem toRuns : Run.ToRuns := Run.messagesToRuns
theorem overRuns : Run.OverRuns := Run.runsToBatches
theorem engineCalls : Run.JoinedCalls := Run.joinedCalls
theorem onEngine : Run.UnforgeableOnEngine := Run.unforgeableOnEngine onMessages numbersOnMessages
theorem engineNumbers : Run.EngineNumbers := Run.engineNumbers
theorem deploys : Run.Deploys := Run.deploys
theorem joinedOnEngine : Run.JoinedOnEngine := Run.joinedOnEngine joinedOnMessages
theorem deployedBound : Run.DeployedBound := Run.deployedBound joinedOnEngine
theorem circuitsCountedTwo : Two.Run.CircuitsCounted := Two.Run.circuitsCounted
theorem programGoodTwo : Two.Run.ProgramGood := Two.Run.programGood
theorem toRunsTwo : Two.Run.ToRuns := Two.Run.messagesToRuns
theorem overRunsTwo : Two.Run.OverRuns := Two.Run.runsToBatches
theorem engineCallsTwo : Two.Run.JoinedCalls := Two.Run.joinedCalls
theorem onEngineTwo : Two.Run.UnforgeableOnEngine := Two.Run.unforgeableOnEngine onMessagesTwo numbersOnMessagesTwo
theorem engineNumbersTwo : Two.Run.EngineNumbers := Two.Run.engineNumbers
theorem deploysTwo : Two.Run.Deploys := Two.Run.deploys
theorem joinedOnEngineTwo : Two.Run.JoinedOnEngine := Two.Run.joinedOnEngine joinedOnMessagesTwo
theorem deployedBoundTwo : Two.Run.DeployedBound := Two.Run.deployedBound joinedOnEngineTwo
theorem opens : Opened.Opens := Opened.opens
theorem toLate : Opened.ToLate := Opened.toLate
theorem looks : Opened.Looks := Opened.looks
theorem openedFigures : Opened.Figures := Opened.figures
theorem specifiedToRuns : Run.SpecifiedToRuns := Run.specifiedToRuns
theorem specifiedCalls : Run.SpecifiedCalls := Run.specifiedCalls
theorem asSpecified : Run.UnforgeableAsSpecified := Run.unforgeableAsSpecified onMessages numbersOnMessages
theorem joinedAsSpecified : Run.JoinedAsSpecified := Run.joinedAsSpecified joinedOnMessages
theorem deployedAsSpecified : Run.DeployedAsSpecified := Run.deployedAsSpecified joinedOnMessages
theorem specifiedNumbers : Run.SpecifiedNumbers := Run.specifiedNumbers
theorem pieceFigure : Run.PieceFigure := Run.pieceFigure
theorem specifiedToRunsTwo : Two.Run.SpecifiedToRuns := Two.Run.specifiedToRuns
theorem specifiedCallsTwo : Two.Run.SpecifiedCalls := Two.Run.specifiedCalls
theorem asSpecifiedTwo : Two.Run.UnforgeableAsSpecified := Two.Run.unforgeableAsSpecified onMessagesTwo numbersOnMessagesTwo
theorem joinedAsSpecifiedTwo : Two.Run.JoinedAsSpecified := Two.Run.joinedAsSpecified joinedOnMessagesTwo
theorem deployedAsSpecifiedTwo : Two.Run.DeployedAsSpecified := Two.Run.deployedAsSpecified joinedOnMessagesTwo
theorem specifiedNumbersTwo : Two.Run.SpecifiedNumbers := Two.Run.specifiedNumbers
theorem pieceFigureTwo : Two.Run.PieceFigure := Two.Run.pieceFigure
theorem solverCalls : Opened.SolverCalls := Opened.solverCalls
theorem setupFigures : Opened.SetupFigures := Opened.setupFigures
theorem solversOnKeys : Run.SolversOnKeys := Run.solversOnKeys
theorem solversOnKeysTwo : Two.Run.SolversOnKeys := Two.Run.solversOnKeys
theorem solversAfter : Run.SolversAfter := Run.solversAfter
theorem solversAfterTwo : Two.Run.SolversAfter := Two.Run.solversAfter
theorem layersToKeys : Run.LayersToKeys := Run.layersToKeys
theorem joinedOnLayers : Run.JoinedOnLayers := Run.joinedOnLayers joinedOnMessages
theorem deployedOnLayers : Run.DeployedOnLayers := Run.deployedOnLayers joinedOnMessages
theorem layeredNumbers : Run.LayeredNumbers := Run.layeredNumbers
theorem layersToKeysTwo : Two.Run.LayersToKeys := Two.Run.layersToKeys
theorem joinedOnLayersTwo : Two.Run.JoinedOnLayers := Two.Run.joinedOnLayers joinedOnMessagesTwo
theorem deployedOnLayersTwo : Two.Run.DeployedOnLayers := Two.Run.deployedOnLayers joinedOnMessagesTwo
theorem layeredNumbersTwo : Two.Run.LayeredNumbers := Two.Run.layeredNumbers
theorem digestsToViews : Run.DigestsToViews := Run.digestsToViews
theorem joinedOnDigests : Run.JoinedOnDigests := Run.joinedOnDigests joinedOnMessages
theorem deployedOnDigests : Run.DeployedOnDigests := Run.deployedOnDigests joinedOnMessages
theorem digestNumbers : Run.DigestNumbers := Run.digestNumbers
theorem digestsToViewsTwo : Two.Run.DigestsToViews := Two.Run.digestsToViews
theorem joinedOnDigestsTwo : Two.Run.JoinedOnDigests := Two.Run.joinedOnDigests joinedOnMessagesTwo
theorem deployedOnDigestsTwo : Two.Run.DeployedOnDigests := Two.Run.deployedOnDigests joinedOnMessagesTwo
theorem digestNumbersTwo : Two.Run.DigestNumbers := Two.Run.digestNumbers
theorem topNumbers : Run.TopNumbers := Run.topNumbers specifiedNumbers layeredNumbers digestNumbers
theorem topNumbersTwo : Two.Run.TopNumbers := Two.Run.topNumbers specifiedNumbersTwo layeredNumbersTwo digestNumbersTwo
theorem rateTwoWide : Two.RateWide := Two.rateWide_of passRateTwo

end MoulinTables.Main
