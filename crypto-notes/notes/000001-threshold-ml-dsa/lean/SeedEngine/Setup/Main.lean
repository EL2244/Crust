import SeedEngine.Setup.Proof.Top
import SeedEngine.Setup.Proof.Calls
import SeedEngine.Setup.Proof.SmallCounts
import SeedEngine.Setup.Proof.Named
import SeedEngine.Setup.Proof.SetCalls
import SeedEngine.Setup.Proof.WholeFresh
import SeedEngine.Setup.Proof.SetLong
import SeedEngine.Keyed.Main
import SeedEngine.Setup.Proof.HedgedTop
import SeedEngine.Setup.Proof.Oracle
import SeedEngine.Setup.Proof.Dealt
import SeedEngine.Setup.Proof.StoredCalls
import SeedEngine.Setup.Proof.DropName
import SeedEngine.Setup.Proof.DealerCalls
import SeedEngine.Setup.Proof.PromiseUnread
import SeedEngine.Setup.Proof.HonestWired
import SeedEngine.Setup.Proof.Families

/-! # The set-up of keys: the theorems -/
namespace SeedEngine.Setup

theorem realizes : Realizes := Proof.realizes
theorem keys : Keys := Proof.keys_of Proof.realizes
theorem solverCalls : SolverCalls := Proof.solverCalls
theorem fromKem : FromKem := Proof.fromKem
theorem fromKemOracle : FromKemOracle := Proof.fromKemOracle
theorem hedged : Hedged := Proof.hedged
theorem fromFresh : FromFresh := Proof.fromFresh Proof.hedged Proof.fromKem
theorem wiredCalls : WiredCalls := Proof.wiredCalls
theorem oneName : OneName := Proof.oneName
theorem dropName : DropName := Proof.dropName
theorem onStored : OnStored := Proof.onStored Proof.realizes
theorem twoLevels : TwoLevels := Proof.twoLevels Proof.fromKem (Proof.onStored Proof.realizes)
theorem dealer : Dealer := Proof.dealer
theorem dealerCalls : DealerCalls := Proof.dealerCalls
theorem onDealt : OnDealt := Proof.onDealt Proof.dealer (Proof.onStored Proof.realizes)
theorem storedCalls : StoredCalls := Proof.storedCalls
theorem feeds : Feeds := Proof.feeds
theorem onStep : OnStep := Proof.onStep_of Keyed.eachKey Keyed.realizesPartly
theorem whole : Whole := Proof.whole_of onStep Proof.fromKem
theorem wholeFresh : WholeFresh := Proof.wholeFresh onStep Proof.hedged Proof.fromKem
theorem freshAtSize : FreshAtSize := Proof.freshAtSize wholeFresh Proof.atSize
theorem fromDealer : FromDealer := Proof.fromDealer Proof.dealer onStep
theorem aboveCalls : AboveCalls := Proof.aboveCalls Keyed.stepReads
theorem beneathCalls : BeneathCalls := Proof.beneathCalls
theorem setCalls : SetCalls := Proof.setCalls
theorem setLong : SetLong := Proof.setLong
theorem setCipher : SetCipher := Proof.setCipher Keyed.longCalls Keyed.inCounterMode
theorem unhedgedCalls : UnhedgedCalls := Proof.unhedgedCalls
theorem agree : Agree := Proof.Promise.agree
theorem oneStream : OneStream := Proof.Promise.oneStream
theorem allStart : AllStart := Proof.Promise.allStart
theorem unguessed : Unguessed := Proof.Promise.unguessed
theorem stores : Stores := Proof.stores
theorem wiredStores : WiredStores := Proof.wiredStores
theorem families : Families := Proof.families
theorem figures : Figures := Proof.figures
theorem atSize : AtSize := Proof.atSize

end SeedEngine.Setup
