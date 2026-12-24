import MoulinCores.Statement
import MoulinCores.Proof.Whole
import MoulinCores.Proof.Late
import MoulinCores.Proof.TableBounds
import MoulinCores.Proof.Normal
import MoulinCores.Proof.Honest.Run
import MoulinCores.Proof.Honest.Again
import MoulinCores.Proof.Rate
import MoulinCores.Proof.Follow.Whole
import MoulinCores.Proof.Lift.Block
import MoulinCores.Proof.Circuits.Gates
import MoulinCores.Proof.Circuits.Nonce
import MoulinCores.Proof.Circuits.Kit
import MoulinCores.Proof.Wire.Second
import MoulinCores.Proof.Wire.FirstKind
import MoulinCores.Proof.Engine.Whole
import MoulinCores.Proof.Engine.First.Whole
import MoulinCores.Proof.Engine.LateFits
import MoulinCores.Proof.Engine.Counted
import MoulinCores.Proof.Engine.Deployed
import MoulinCores.Proof.Engine.Specified.FirstBound
import MoulinCores.Proof.Engine.Specified.Figures
import MoulinCores.Proof.Engine.Keyed.Keys
import MoulinCores.Proof.Engine.Keyed.Kept
import MoulinCores.Proof.Engine.Keyed.Tables
import MoulinCores.Proof.Engine.Keyed.Whole
import SeedEngine.Specified.Main
import MoulinCores.Proof.Engine.KeyedFirst.Whole
import MoulinCores.Proof.Engine.KeyedFirst.Keys
import MoulinCores.Proof.Engine.KeyedFirst.Kept
import MoulinCores.Proof.Engine.KeyedFirst.Pool
import MoulinCores.Proof.Engine.KeyedFirst.Tables
import MoulinCores.Proof.Engine.Provided.Whole
import MoulinCores.Proof.Quantum.Whole
import MoulinCores.Proof.Quantum.Keys
import MoulinCores.Proof.Profiles
import MoulinCores.Proof.Sampled.Numbers
import MoulinCores.Proof.Sampled.Game
import MoulinCores.Proof.Sampled.Chains
import MoulinCores.Proof.Sampled.Rows
import MoulinCores.Proof.KeyValues
import MoulinCores.Proof.Joined.Second
import MoulinCores.Proof.Joined.FirstKind
import MoulinCores.Proof.Joined.Counts
import MoulinCores.Proof.Trits
import MoulinCores.Proof.Sampled.Exist

/-! # Serac: the theorems -/
namespace MoulinCores.Main

theorem aliasTables : Alias := MoulinCores.aliasTables
theorem coinTail : CoinTail := MoulinCores.coinTail
theorem shifts : Shifts := MoulinCores.shifts
theorem verdict : Verdict := MoulinCores.verdict coinTail
theorem tableBounds : TableBounds := MoulinCores.tableBounds
theorem normalNoise : NormalNoise := MoulinCores.normalNoise
theorem arc : Arc := MoulinCores.arc
theorem points : Points := MoulinCores.points
theorem goodMatrices : GoodMatrices := MoulinCores.goodMatrices
theorem oneReader : OneReader := MoulinCores.oneReader
theorem shows : Shows := shows_of tableBounds stepLate
theorem unforgeable : Unforgeable := unforgeable_of shows
theorem inNumbers : InNumbers := MoulinCores.inNumbers unforgeable
theorem forgerCalls : ForgerCalls := MoulinCores.forgerCalls
theorem manyKeys : ManyKeys := MoulinCores.manyKeys
theorem cells : Cells := MoulinCores.cells
theorem completes : Completes := MoulinCores.completes
theorem signsWhen : SignsWhen := MoulinCores.signsWhen
theorem maySign : MaySign := MoulinCores.maySign verdict
theorem signsBeside : SignsBeside := MoulinCores.signsBeside
theorem rateBeside : RateBeside := MoulinCores.rateBeside
theorem servesAgain : ServesAgain := MoulinCores.servesAgain verdict
theorem rate : Rate := MoulinCores.rate
theorem anyGains : AnyGains := anyGains_of shows
theorem quantumBound : QuantumBound := MoulinCores.quantumBound anyGains
theorem quantumNumbers : QuantumNumbers := MoulinCores.quantumNumbers quantumBound
theorem quantumHosts : QuantumHosts := MoulinCores.quantumHosts
theorem quantumKeyed : QuantumKeyed := MoulinCores.quantumKeyed anyGains
theorem eachKey : EachKey := MoulinCores.eachKey
theorem unforgeableKeyed : UnforgeableKeyed := MoulinCores.unforgeableKeyed unforgeable
theorem dominated : Dominated := MoulinCores.dominated oneReader
theorem noise : Noise := MoulinCores.noise
theorem rows : Rows := MoulinCores.rows
theorem sampledNumbers : SampledNumbers := MoulinCores.sampledNumbers dominated noise inNumbers
theorem chainsExist : ChainsExist := MoulinCores.chainsExist
theorem trits : Trits := MoulinCores.trits
theorem masks : Masks := MoulinCores.masks
theorem move : Move := MoulinCores.move
theorem maskedTest : MaskedTest := MoulinCores.maskedTest
theorem keyRatio : KeyRatio := MoulinCores.keyRatio
theorem encodes : Encodes := MoulinCores.encodes
theorem ringTop : RingTop := MoulinCores.ringTop
theorem inRange : InRange := MoulinCores.inRange
theorem newBlock : NewBlock := MoulinCores.newBlock
theorem engineFits : EngineFits := MoulinCores.engineFits
theorem tables : Circuits.Tables := Circuits.tables
theorem nonceGates : Circuits.NonceGates := Circuits.nonceGates
theorem kitGates : Circuits.KitGates := Circuits.kitGates_kept
theorem nonceLaw : Circuits.NonceLaw := Circuits.nonceLaw
theorem kitLaw : Circuits.KitLaw := Circuits.kitLaw
theorem covered : Circuits.Covered := Circuits.covered
theorem realizes : Wire.Translates := Wire.realizes
theorem translatorCalls : Wire.TranslatorCalls := Wire.translatorCalls
theorem onMessages : Wire.UnforgeableOnMessages := Wire.onMessages unforgeable
theorem numbersOnMessages : Wire.NumbersOnMessages := Wire.numbers inNumbers
theorem realizesFirst : Wire.First.Translates := Wire.First.realizes
theorem translatorCallsFirst : Wire.First.TranslatorCalls := Wire.First.translatorCalls
theorem onMessagesFirst : Wire.First.UnforgeableOnMessages := Wire.First.onMessages unforgeable
theorem numbersOnMessagesFirst : Wire.First.NumbersOnMessages := Wire.First.numbers inNumbers
theorem shownKey : ShownKey := MoulinCores.shownKey keyRatio
theorem joinedNumbers : JoinedNumbers := MoulinCores.joinedNumbers shownKey sampledNumbers
theorem joinedSecond : Wire.Joined := Wire.joinedBound_holds keyRatio noise realizes translatorCalls inNumbers
theorem joinedFirst : Wire.First.Joined := Wire.First.joinedBound_holds keyRatio noise realizesFirst translatorCallsFirst inNumbers
theorem joinedCounts : JoinedCounts := MoulinCores.joinedCounts forgerCalls translatorCalls translatorCallsFirst
theorem lateFits : Run.LateFits := Run.lateFits
theorem programsGood : Run.ProgramsGood := Run.programsGood
theorem toRuns : Run.ToRuns := Run.messagesToRuns
theorem overRuns : Run.OverRuns := Run.runsToBatches
theorem engineCalls : Run.JoinedCalls := Run.joinedCalls
theorem onEngine : Run.UnforgeableOnEngine := Run.unforgeableOnEngine onMessages
theorem numbersOnEngine : Run.NumbersOnEngine := Run.inNumbersOnEngine numbersOnMessages
theorem joinedOnEngine : Run.JoinedOnEngine := Run.joinedOnEngine joinedSecond joinedCounts
theorem circuitsCounted : Run.CircuitsCounted := Run.circuitsCounted
theorem deploys : Run.Deploys := Run.deploys
theorem deployedBound : Run.DeployedBound := Run.deployedBound joinedOnEngine
theorem toRunsFirst : Run.First.ToRuns := Run.First.messagesToRuns
theorem overRunsFirst : Run.First.OverRuns := Run.First.runsToBatches
theorem engineCallsFirst : Run.First.JoinedCalls := Run.First.joinedCalls
theorem onEngineFirst : Run.First.UnforgeableOnEngine := Run.First.unforgeableOnEngine onMessagesFirst
theorem joinedOnEngineFirst : Run.First.JoinedOnEngine := Run.First.joinedBound joinedFirst joinedCounts
theorem deployedFirst : Run.First.DeployedBound := Run.First.deployedBound joinedOnEngineFirst
theorem errorsAtSize : Run.ErrorsAtSize := Run.errorsAtSize_of SeedEngine.perLink
theorem idealIsRuns : Run.IdealIsRuns := Run.idealIsRuns
theorem specifiedCalls : Run.SpecifiedCalls := Run.specifiedCalls
theorem onSpecified : Run.OnSpecified := Run.onSpecified_of programsGood joinedSecond joinedCounts SeedEngine.Specified.whole
theorem idealIsRunsFirst : Run.First.IdealIsRuns := Run.First.idealIsRuns
theorem specifiedCallsFirst : Run.First.SpecifiedCalls := Run.First.specifiedCalls
theorem onSpecifiedFirst : Run.First.OnSpecified :=
  Run.First.onSpecified_of programsGood overRunsFirst joinedFirst joinedCounts SeedEngine.Specified.whole
theorem keysToRuns : Run.KeysToRuns := Run.keysToRuns_of Run.Keyed.stepKeys (Run.Keyed.stepTables Run.Keyed.stepKept) Run.Keyed.stepRight
theorem keyedCalls : Run.KeyedCalls := Run.keyedCalls
theorem onKeys : Run.OnKeys := Run.onKeys_of programsGood joinedSecond joinedCounts SeedEngine.Specified.whole keysToRuns
theorem keysToRunsFirst : Run.First.KeysToRuns := Run.First.keysToRuns_of Run.First.Keyed.stepKeys (Run.First.Keyed.stepPool_of Run.First.Keyed.stepKept)
  (Run.First.Keyed.stepTables_of Run.First.Keyed.stepKept) Run.First.Keyed.stepRight
theorem keyedCallsFirst : Run.First.KeyedCalls := Run.First.keyedCalls
theorem onKeysFirst : Run.First.OnKeys :=
  Run.First.onKeys_of programsGood overRunsFirst joinedFirst joinedCounts SeedEngine.Specified.whole keysToRunsFirst
theorem sketchPlain : Run.SketchPlain := Run.sketchPlain
theorem provides : Run.Provides := Run.provides
theorem providedSecond : Run.ProvidedSecond := Run.providedSecond_of onSpecified
theorem providedFirst : Run.First.Provided := Run.First.provided_of onSpecifiedFirst
theorem providedKeys : Run.ProvidedKeys := Run.providedKeys_of onKeys
theorem providedKeysFirst : Run.First.ProvidedKeys := Run.First.providedKeys_of onKeysFirst

end MoulinCores.Main
