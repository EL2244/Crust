import Ml87.Glaze.Game.Statement.Series
-- A copy of `Glaze.Game.Proof.Fixed.SeriesPlan` at the constants of ML-DSA-87.
/-! # The series and the Newton steps: the parts of the proof -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open JointTest

theorem seriesSharp_of (hN : NormalSeries) (hR : RadiusSeries) (hK : KeepSeries) (hS : NewtonSteps) : SeriesSharp :=
  fun ρ row reciprocal root h => ⟨hN, hR, hK, hS ρ row reciprocal root h⟩

end Glaze.Game.Fixed
