import LowerBounds.Joint.Proof.HelpersVar
import LowerBounds.Joint.Proof.Pairs
import LowerBounds.Joint.Proof.ShortPiecesOne
import LowerBounds.Joint.Proof.ShortPiecesLong
import LowerBounds.Joint.Proof.MeanPair
import LowerBounds.Joint.Proof.Induced
import LowerBounds.Joint.Proof.Dealt
import LowerBounds.Joint.Proof.Seeds
import LowerBounds.Joint.Proof.NearWrap
import LowerBounds.Joint.Proof.NoRange
import LowerBounds.Joint.Proof.Transfer
import LowerBounds.Joint.Proof.WaysOut
import LowerBounds.Joint.Proof.Shamir
import LowerBounds.Joint.Proof.Slack
import LowerBounds.Joint.Proof.KeyFree
import LowerBounds.Joint.Proof.OneShare
import LowerBounds.Joint.Proof.Material

/-! # The theorems on joint nonces, short shares and linear votes

The claims are stated in `LowerBounds.Joint.Statement`. -/

namespace LowerBounds.Joint

theorem order : ClaimOrder := @claimOrder
theorem noWrap : ClaimNoWrap := @claimNoWrap
theorem degree : ClaimDegree := @claimDegree
theorem protocol : ClaimProtocol := @claimProtocol
theorem clipped : ClaimClipped := @claimClipped
theorem stockWidth : ClaimStockWidth := @claimStockWidth
theorem nearWrap : ClaimNearWrap := @claimNearWrap
theorem stockDegreeThree : ClaimStockDegreeThree := @claimStockDegreeThree
theorem pairwise : ClaimPairwise := @claimPairwise
theorem calls : ClaimCalls := @claimCalls
theorem callsBox : ClaimCallsBox := @claimCallsBox
theorem stockCalls : ClaimStockCalls := @claimStockCalls
theorem meanPair : ClaimMeanPair := @claimMeanPair
theorem dealt : ClaimDealt := @claimDealt
theorem helpers : ClaimHelpers := @claimHelpers
theorem helpersVar : ClaimHelpersVar := @claimHelpersVar
theorem acceptedCalls : ClaimAcceptedCalls := @claimAcceptedCalls
theorem acceptedHelpers : ClaimAcceptedHelpers := @claimAcceptedHelpers
theorem caught : ClaimCaught := @claimCaught
theorem callsClipped : ClaimCallsClipped := @claimCallsClipped
theorem noRangeCalls : ClaimNoRangeCalls := @claimNoRangeCalls
theorem noRangeHelpers : ClaimNoRangeHelpers := @claimNoRangeHelpers
theorem seededHelpers : ClaimSeededHelpers := @claimSeededHelpers
theorem boxCharacters : ClaimBoxCharacters := @claimBoxCharacters
theorem nonceGivesOT : ClaimNonceGivesOT := @claimNonceGivesOT
theorem nonceGivesOTTests : ClaimNonceGivesOTTests := @claimNonceGivesOTTests
theorem productGivesOT : ClaimProductGivesOT := @claimProductGivesOT
theorem uniformSum : ClaimUniformSum := @claimUniformSum
theorem parityHidden : ClaimParity := @claimParity
theorem openedSquare : ClaimOpenedSquare := @claimOpenedSquare
theorem openCommitment : ClaimOpenCommitment := @claimOpenCommitment
theorem shamirBlind : ClaimShamirBlind := @claimShamirBlind
theorem insider : ClaimInsider := @claimInsider
theorem masks : ClaimMasks := @claimMasks
theorem noKeyFree : ClaimNoKeyFree := @claimNoKeyFree
theorem noKeyFreeExact : ClaimNoKeyFreeExact := @claimNoKeyFreeExact
theorem inducedParts : ClaimInducedParts := @claimInducedParts
theorem inducedSum : ClaimInducedSum := @claimInducedSum
theorem hiddenVectors : ClaimHiddenVectors := @claimHiddenVectors
theorem decodableMasks : ClaimDecodableMasks := @claimDecodableMasks
theorem maskEntropy : ClaimMaskEntropy := @claimMaskEntropy
theorem shortPieces : ClaimShortPieces := @claimShortPieces
theorem oneCurious : ClaimOneCurious := @claimOneCurious
theorem longShift : ClaimLongShift := @claimLongShift
theorem schur : ClaimSchur := @claimSchur
theorem slackTest : ClaimSlackTest := @claimSlackTest
theorem slackVar : ClaimSlackVar := @claimSlackVar
theorem pieces : ClaimPieces := @claimPieces
theorem oneShare : ClaimOneShare := @claimOneShare
theorem ringOneShare : ClaimRingOneShare := @claimRingOneShare
theorem ringOntoF2 : ClaimRingOntoF2 := @claimRingOntoF2
theorem slots : ClaimSlots := @claimSlots
theorem pool : ClaimPool := @claimPool
theorem material : ClaimMaterial := @claimMaterial
theorem noBlame : ClaimNoBlame := @claimNoBlame
theorem blame : ClaimBlame := @claimBlame

end LowerBounds.Joint
