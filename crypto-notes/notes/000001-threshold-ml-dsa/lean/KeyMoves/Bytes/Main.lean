import KeyMoves.Bytes.Proof.Top
import KeyMoves.Bytes.Proof.Solvers

/-! # Moves of a key on bytes: the top theorems -/
namespace KeyMoves.Bytes.Main

theorem realizes : Bytes.Realizes := Bytes.realizes
theorem notLost : Bytes.NotLost := Bytes.notLost
theorem picksOnBytes : PicksOnBytes := Bytes.picksOnBytes
theorem solverCalls : SolverCalls := Bytes.solverCalls

end KeyMoves.Bytes.Main
