import Glaze.Centred.Game.Proof.Fixed.Top
import Glaze.Centred.Game.Statement.Series
-- A copy of a part of `Glaze.Game.Proof.Fixed.Code` for lists of rows, files and three widths.
/-! # The code meets its bound when its programs do and the series is sharp -/
namespace Glaze.Game.Fixed

theorem codeMeets_of (hM : ProgramsMeet) (hS : SeriesSharp) : CodeMeets := fun ρ row reciprocal root start =>
  hM ρ row _ (hS ρ row reciprocal root start)

end Glaze.Game.Fixed
