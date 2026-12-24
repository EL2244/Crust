import Glaze.Centred.Game.Statement.Series
-- A copy of `Glaze.Game.Proof.Fixed.SeriesPlan` for lists of rows, files and three widths.
/-! # The series and the Newton steps: the parts of the proof -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open JointTest

theorem seriesSharp_of (hN : NormalSeries) (hR : RadiusSeries) (hK : KeepSeries) (hS : NewtonSteps) : SeriesSharp :=
  fun ρ row reciprocal root h => ⟨hN, hR, hK, hS ρ row reciprocal root h⟩

end Glaze.Game.Fixed
