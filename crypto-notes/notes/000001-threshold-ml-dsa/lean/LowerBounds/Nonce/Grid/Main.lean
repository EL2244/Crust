import LowerBounds.Nonce.Grid.Proof.Challenge
/-! # A joint grid with local fine pieces: the theorems -/
namespace LowerBounds.Nonce.Grid.Main
theorem readsResponse : ReadsResponse := Grid.readsResponse
theorem rateBound : RateBound := Grid.rateBound
theorem challengesFit : ChallengesFit := Grid.challengesFit
theorem mldsa65 : Mldsa65 := Grid.mldsa65
end LowerBounds.Nonce.Grid.Main
