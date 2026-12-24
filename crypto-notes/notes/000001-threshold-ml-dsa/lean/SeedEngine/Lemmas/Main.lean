import SeedEngine.Proof.Sharing
import SeedEngine.Proof.Pads
import SeedEngine.Proof.Covers
import SeedEngine.Proof.CheckRing
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.CheckVerdict
import SeedEngine.Proof.ChainFolds
import SeedEngine.Proof.ChainTree
import SeedEngine.Proof.Link
import SeedEngine.Proof.LinkTree
import SeedEngine.Proof.Slots
import SeedEngine.Proof.Rows
import SeedEngine.Proof.Ties
import SeedEngine.Proof.Join
import SeedEngine.Proof.Spare
import SeedEngine.Proof.Turned
import SeedEngine.Proof.TreeOrders

/-! # The engine on seeds: the lemmas

These are lemmas of algebra and probability under the engine, each proved apart: sharing from seeds, wires and rows, pads, covers
and Join on uniform values, the check and the tree for one coin and for each call of a classical random oracle, and the two
coins of the link.

The following have no claim in this file: the protocol, its functionality, its simulator and its error bound (Theorems 1 and 2);
Lemma 1 (a), Lemma 2, Lemma 3 as a whole, Lemma 4 as a whole and the test of Lemma 5; the PRF, the set-up, salts and carried wires,
and so the step from seeds that corrupt parties make to values fixed before the first call; a call on an opened coin before it
shows; quantum calls of the oracle; and any statement on ML-DSA. -/
namespace SeedEngine

theorem onePolynomial : OnePolynomial := Proof.onePolynomial
theorem readsOwn : ReadsOwn := Proof.readsOwn
theorem onePiece : OnePiece := Proof.onePiece
theorem linear : Linear := Proof.linear
theorem interpolates : Interpolates := Proof.interpolates
theorem fills : Fills := Proof.fills
theorem oneValue : OneValue := Proof.oneValue
theorem honestMembers : HonestMembers := Proof.honestMembers
theorem lifted : Lifted := Proof.lifted
theorem gamma : Gamma := Proof.gamma
theorem pads : Pads := Proof.pads
theorem joinGuess : JoinGuess := Proof.joinGuess
theorem idealSize : IdealSize := Proof.idealSize
theorem fewRoots : FewRoots := Proof.fewRoots
theorem weights : Weights := Proof.weights
theorem levelError : LevelError := Proof.levelError
theorem levelSound : LevelSound := Proof.levelSound
theorem openIdeal : OpenIdeal := Proof.openIdeal
theorem lastMask : LastMask := Proof.lastMask
theorem blinds : Blinds := Proof.blinds
theorem verdictTerms : VerdictTerms := Proof.verdictTerms
theorem noFold : NoFold := Proof.noFold
theorem hashed : Hashed := Proof.hashed
theorem foldsHashed : FoldsHashed := Proof.foldsHashed_of Proof.weights Proof.levelSound
theorem atOnceHashed : AtOnceHashed := Proof.atOnceHashed_of Proof.weights
theorem tieError : TieError := Proof.tieError
theorem firstCoin : FirstCoin := Proof.firstCoin
theorem sizes : Sizes := Proof.sizes
theorem secondCoin : SecondCoin := Proof.secondCoin
theorem leaves : Leaves := Proof.leaves
theorem treeShape : TreeShape := Proof.treeShape
theorem treeComplete : TreeComplete := Proof.treeComplete
theorem treeSound : TreeSound := Proof.treeSound
theorem treeHashed : TreeHashed := Proof.treeHashed_of Proof.treeShape Proof.treeSound
theorem treeShapeAt : TreeShapeAt := Proof.treeShapeAt
theorem treeCompleteAt : TreeCompleteAt := Proof.treeCompleteAt
theorem treeSoundAt : TreeSoundAt := Proof.treeSoundAt
theorem orderLast : OrderLast := Proof.orderLast
theorem orderFirst : OrderFirst := Proof.orderFirst
theorem turnedFirst : TurnedFirst := Proof.turnedFirst
theorem packed : Packed := Proof.packed
theorem coordinates : Coordinates := Proof.coordinates
theorem covers : Covers := Proof.covers
theorem oneLabel : OneLabel := Proof.oneLabel
theorem anchors : Anchors := Proof.anchors
theorem slotTest : SlotTest := Proof.slotTest
theorem wires : Wires := Proof.wires
theorem rowTrue : RowTrue := Proof.rowTrue
theorem bitWires : BitWires := Proof.bitWires
theorem levelShares : LevelShares := Proof.levelShares
theorem truePasses : TruePasses := Proof.truePasses
theorem groups : Groups := Proof.groups
theorem lanes : Lanes := Proof.lanes
theorem exponents : Exponents := Proof.exponents
theorem linkCoins : LinkCoins := Proof.linkCoins
theorem joinTests : JoinTests := Proof.joinTests
theorem coversDirect : CoversDirect := Proof.coversDirect
theorem coversReduced : CoversReduced := Proof.coversReduced
theorem packedReduced : PackedReduced := Proof.packedReduced
theorem slotWeights : SlotWeights := Proof.slotWeights
theorem branched : Branched := Proof.branched
theorem batchHashed : BatchHashed := Proof.batchHashed
theorem turnedComplete : TurnedComplete := Proof.turnedComplete
theorem turnedHashed : TurnedHashed := Proof.turnedHashed

end SeedEngine
