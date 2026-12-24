import SeedEngine.Keyed.Proof.Top
import SeedEngine.Keyed.Proof.Parts
import SeedEngine.Keyed.Proof.Second
import SeedEngine.Keyed.Proof.Counter
import SeedEngine.Keyed.Proof.LaidTables
import SeedEngine.Keyed.Proof.LaidCalls

/-! # The engine on seeds: from keys to streams -/
namespace SeedEngine.Keyed

theorem realizes : Realizes := Proof.realizes
theorem realizesPartly : RealizesPartly := Proof.realizesPartly
theorem realizesOracle : RealizesOracle := Proof.realizesOracle
theorem oracleAtSize : OracleAtSize := Proof.oracleAtSize
theorem realizesLaid : RealizesLaid := Proof.realizesLaid
theorem laidAtSize : LaidAtSize := Proof.laidAtSize
theorem laidOnTables : LaidOnTables := Proof.laidOnTables
theorem queriesLaid : QueriesLaid := Proof.queriesLaid
theorem twoSets : TwoSets := Proof.twoSets
theorem twoSetsPartly : TwoSetsPartly := Proof.twoSetsPartly
theorem twoSetsAtSize : TwoSetsAtSize := Proof.twoSetsAtSize
theorem secondChoice : SecondChoice := Proof.secondChoice
theorem twoSetsOracle : TwoSetsOracle := Proof.twoSetsOracle
theorem sameRun : SameRun := Proof.sameRun
theorem furtherSet : FurtherSet := Proof.furtherSet
theorem longTerms : LongTerms := Proof.longTerms
theorem longParts : LongParts := Proof.longParts
theorem cipherTerms : CipherTerms := Proof.cipherTerms
theorem cipherKey : CipherKey := Proof.cipherKey
theorem inCounterMode : InCounterMode := Proof.inCounterMode
theorem inParts : InParts := Proof.inParts
theorem partCalls : PartCalls := Proof.partCalls
theorem keepsBound : KeepsBound := Proof.keepsBound
theorem toStreams : ToStreams := Proof.toStreams
theorem toStreamsOracle : ToStreamsOracle := Proof.toStreamsOracle
theorem toValues : ToValues := Proof.toValues
theorem queries : Queries := Proof.queries
theorem termCount : Terms := Proof.termCount
theorem sameGame : SameGame := Proof.sameGame
theorem onTables : OnTables := Proof.onTables
theorem stepAgrees : StepAgrees := Proof.stepAgrees
theorem agrees : Agrees := Proof.agrees
theorem ownKeys : OwnKeys := Proof.ownKeys
theorem stepReads : StepReads := Proof.stepReads
theorem samePrf : SamePrf := Proof.samePrf
theorem eachKey : EachKey := Proof.eachKey
theorem keyCalls : KeyCalls := Proof.keyCalls
theorem longStreams : LongStreams := Proof.longStreams
theorem longCalls : LongCalls := Proof.longCalls

end SeedEngine.Keyed
