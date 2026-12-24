import KeyMoves.Fine.Proof

/-! # Moves of a key on rows: the calls of the forger by signing moves -/
namespace KeyMoves.Fine.Main

theorem fineMany : FineMany := KeyMoves.fineMany
theorem fineMoved : FineMoved := KeyMoves.fineMoved
theorem fineServed : OnEngine.FineServed := OnEngine.fineServed
theorem fineFigures : FineFigures := KeyMoves.fineFigures

end KeyMoves.Fine.Main
