import KeyMoves.Bytes.Proof.Core
import KeyMoves.Bytes.Proof.Picks

/-! # The claims on bytes -/
namespace KeyMoves.Bytes

theorem realizes : Realizes := realizes_of coreRealizes
theorem notLost : NotLost := notLost_of coreNotLost

end KeyMoves.Bytes
