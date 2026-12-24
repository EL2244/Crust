import Glaze.Proof.CombLaw
import Glaze.Proof.LatentLaw
import Glaze.Proof.Cheaters
import Ml87.Common.Dist
import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Common.Tools.Product
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Common.Oracle
import Glaze.Statement.Forced
import Glaze.Proof.Top
import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Steps.Proof.KeyCheck
import Glaze.Proof.Release
import Glaze.Proof.Ratio
import Glaze.Proof.Lack
import Glaze.Proof.LackConvex
import Glaze.Proof.MeanLack
import Glaze.Proof.CombTable
import Ml87.Glaze.Steps.Proof.JoinedOf
import Ml87.Glaze.Steps.Proof.Moment
import Ml87.Glaze.Steps.Statement.Chain
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Steps.Proof.Figures
-- A copy of `Glaze.Main`, cut to what is used here, with no constant changed.
/-! # Glaze: five lemmas of the source under short names

These are steps of proofs in `Game/Proof`, and this file claims nothing. -/
namespace Glaze

theorem comb' : Comb := comb
theorem excessMean' : ExcessMean := excessMean
theorem keyCheck' : KeyCheck := Proof.keyCheck
theorem combFigures' : CombFigures := Proof.combFigures
theorem combConvex' : CombConvex := Proof.combConvex_of Proof.combFigures Proof.lackConvex
end Glaze
