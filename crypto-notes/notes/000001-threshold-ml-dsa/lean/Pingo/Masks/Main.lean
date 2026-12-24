import Pingo.Masks.Statement
import Pingo.Masks.Proof.Joined
import Pingo.Masks.Proof.Hidden
/-! # Pingo, integer masks: the theorems -/
namespace Pingo.Masks

theorem range : Range := Proof.range'
theorem linear : Linear := Proof.linear
theorem deviation : Deviation := Proof.deviation
theorem majorant : Majorant := Proof.majorant
theorem mixture : Mixture := Proof.mixture
theorem anywhere : Anywhere := Proof.anywhere
theorem jValue : JValue := Proof.jValue
theorem moment : Moment := Proof.moment
theorem split : Split := Proof.split
theorem sureTotal : SureTotal := Proof.sureTotal
theorem game5 : Game5 := Proof.game5_of moment split (lt_trans (by norm_num) jValue.1).le
theorem printed : Printed := Proof.printed_of game5
theorem ahead : Ahead := Proof.ahead
theorem fromStreams : FromStreams := Proof.fromStreams_of game5
theorem inTurn : InTurn := Proof.inTurn
theorem maskRange : MaskRange := Proof.maskRange
theorem kept : Kept := Proof.kept
theorem sent : Sent := Proof.sent
theorem overflow : Overflow := Proof.overflow
theorem overflowProof : OverflowProof := Proof.overflowProof
theorem parity : Parity := Proof.parity
theorem half : Half := Proof.half
theorem priced : Priced := Proof.priced
theorem counted : Counted := Proof.counted
theorem hop : Hop := Proof.hop
theorem hopFromStreams : HopFromStreams := Proof.hopFromStreams
theorem onRow : OnRow := Proof.onRow

end Pingo.Masks
