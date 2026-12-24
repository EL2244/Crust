import Rime.Estimates.Proof.Figures.Join
import Rime.Estimates.Proof.GridRows
import Rime.Estimates.Repair.Proof.Stock.PieceTop
namespace Rime.Estimates.Figs
theorem holdsFlags : HoldsFlags := holdsFlags_of Piece.lemmas fun ρ hρ => (Grid.rows_sound ρ hρ).1
end Rime.Estimates.Figs
