import AllLive.Proof.Adaptive.Top
import AllLive.Proof.KeyOnly.Top
import AllLive.Proof.Numbers
import AllLive.Proof.Published
import AllLive.Proof.Solvers.Top
import AllLive.Witness.Quantum
import AllLive.Witness.Figures
import AllLive.Witness.Pieces
import AllLive.Witness.Played
/-! # The all-live signer: the theorems -/
namespace AllLive

theorem unforgeable : Claim := Proof.claim
theorem quantumBound : QuantumBound := Proof.quantumBound
theorem atThreeOfFive : AtThreeOfFive := Proof.atThreeOfFive
theorem withNumbers : WithNumbers := Proof.withNumbers
theorem published : Published := Proof.published
theorem keyOnlyEnd : KeyOnlyEnd := Proof.keyOnlyEnd
theorem keyOnlyCheap : KeyOnlyCheap := Proof.keyOnlyCheap
theorem adaptive : Adaptive := Proof.adaptive
theorem adaptiveBound : AdaptiveBound := Proof.adaptiveBound
theorem host : Host := Proof.host
theorem solvers : Solvers := Proof.solvers
theorem stockInstance : StockInstance := fun _ _ _ h => by simp only [advKey, Row.secretLaw, h]
theorem piecesSplit : PiecesSplit := Proof.splits
theorem cheap : Cheap := Proof.cheap
theorem shortShift : ShortShift := Proof.shortShift
theorem ruleOnIntegers : RuleOnIntegers := Proof.ruleOnIntegers
theorem padNear : PadNear := Proof.padNear
theorem sharpSum : SharpSum := Proof.sharpSum
theorem inputMass : InputMass := Proof.input_mass
theorem filterRate : FilterRate := Proof.filterRate

theorem rowsFit : Witness.RowsFit := Witness.rowsFit
theorem piecesPass : Witness.PiecesPass := Witness.piecesPass
theorem figuresMet : Witness.FiguresMet := Witness.figuresMet
theorem passRate : Witness.PassRate := Witness.passRate
theorem sharpCosts : Witness.SharpCosts := Witness.sharpCosts
theorem won : Witness.Won := Witness.won
theorem wonQuantum : Witness.WonQuantum := Witness.wonQuantum
theorem played : Witness.Played := Witness.played

end AllLive
