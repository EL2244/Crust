import LowerBounds.Reductions.Proof.Rounding
import LowerBounds.Reductions.Proof.LockSignature
import LowerBounds.Reductions.Proof.Stock
import LowerBounds.Reductions.Proof.Lenient
import LowerBounds.Reductions.Proof.Edge
import LowerBounds.Reductions.Proof.Outputs
import LowerBounds.Reductions.Proof.Nonce
import LowerBounds.Reductions.Proof.OneKey
import LowerBounds.Reductions.Proof.GuessMany
/-! # What a plain reduction to the stock signer demands: the theorems -/
namespace LowerBounds.Reductions.Main
theorem openCommitmentShowsKey : OpenCommitmentShowsKey := Reductions.openCommitmentShowsKey
theorem highBitsNotAdditive : HighBitsNotAdditive := Reductions.highBitsNotAdditive
theorem carryInEachCell : CarryInEachCell := Reductions.carryInEachCell
theorem lockOnLine : LockOnLine := Reductions.lockOnLine
theorem lockOnSpace : LockOnSpace := Reductions.lockOnSpace
theorem lockUneven : LockUneven := Reductions.lockUneven
theorem perfectRangeLock : PerfectRangeLock := Reductions.perfectRangeLock
theorem rangeLock : RangeLock := Reductions.rangeLock
theorem lockPerSignature : LockPerSignature := Reductions.lockPerSignature
theorem simulation : Simulation := Reductions.simulation
theorem shownSignatures : ShownSignatures := Reductions.shownSignatures
theorem rareKind : RareKind := Reductions.rareKind
theorem chosenKind : ChosenKind := Reductions.chosenKind
theorem strongIsSuf : StrongIsSuf := Reductions.strongIsSuf
theorem allSignable : AllSignable := Reductions.allSignable
theorem oneShortKey : OneShortKey := Reductions.oneShortKey
theorem mostlyRegular : MostlyRegular := Reductions.mostlyRegular
theorem freshPoint : FreshPoint := Reductions.freshPoint
theorem freshSignature : FreshSignature := Reductions.freshSignature
theorem fewHints : FewHints := Reductions.fewHints
theorem stockSet : StockSet := Reductions.stockSet
theorem nearNonce : NearNonce := Reductions.nearNonce
theorem wideResponses : WideResponses := Reductions.wideResponses
theorem oneRound : OneRound := Reductions.oneRound
theorem fewOutputs : FewOutputs := Reductions.fewOutputs
theorem domination : Domination := Reductions.domination
theorem threeNonces : ThreeNonces := Reductions.threeNonces
theorem stockSpread : StockSpread := Reductions.stockSpread
theorem threeNoncesTest : ThreeNoncesTest := Reductions.threeNoncesTest
theorem shortMessages : ShortMessages := Reductions.shortMessages
theorem hintGate : HintGate := Reductions.hintGate
theorem lenientIsSuf : LenientIsSuf := Reductions.lenientIsSuf
theorem lenientFromLattices : LenientFromLattices := Reductions.lenientFromLattices
theorem outsideStockSet : OutsideStockSet := Reductions.outsideStockSet
theorem edgeMass : EdgeMass := Reductions.edgeMass
theorem narrowResponses : NarrowResponses := Reductions.narrowResponses
theorem fewOnPlane : Guess.FewOnPlane := Guess.fewOnPlane
theorem fewShare : Guess.FewShare := Guess.fewShare
theorem fewOnPlane65 : Guess.FewOnPlane65 := Guess.fewOnPlane65
theorem oneOpening : Guess.OneOpening := Guess.oneOpening
theorem standsIn : Guess.StandsIn := Guess.standsIn
theorem lossOnToken : Guess.LossOnToken := Guess.lossOnToken
theorem guesserForges : Guess.GuesserForges := Guess.guesserForges
theorem lossFactor : Guess.LossFactor := Guess.lossFactor
theorem lossOnTokens : Guess.LossOnTokens := Guess.lossOnTokens
theorem guesserManyForges : Guess.GuesserManyForges := Guess.guesserManyForges
theorem lossFactorMany : Guess.LossFactorMany := Guess.lossFactorMany
end LowerBounds.Reductions.Main
