import Ml87.Glaze.Centred.Game.Proof.Fixed.Top
import Ml87.Glaze.Centred.Game.Statement.Series
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Code` at the constants of ML-DSA-87.
/-! # The code meets its bound when its programs do and the series is sharp -/
namespace Glaze.Game.Fixed

theorem codeMeets_of (hM : ProgramsMeet) (hS : SeriesSharp) : CodeMeets := fun ρ row reciprocal root start =>
  hM ρ row _ (hS ρ row reciprocal root start)

end Glaze.Game.Fixed
