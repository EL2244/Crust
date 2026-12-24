import Ml87.Glaze.Centred.Game.Fixed.Series
import Ml87.Glaze.Centred.JointTest.Redraw.Main
import Ml87.Glaze.Centred.Game.Engine.Main
import Ml87.Glaze.Centred.Game.Proof.Engine.All
import Ml87.Glaze.Centred.Game.Witness.All
-- A copy of `Glaze.Centred.Tops.Fixed.Main` at the constants of ML-DSA-87.
/-! # Glaze at ML-DSA-87: samplers in fixed point, and the engine, the seeds and the samplers around each bound -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem Fixed.redrawn : _root_.Glaze.Game.Redrawn := _root_.Glaze.Game.Fixed.Main.redrawn
theorem Fixed.copies : _root_.Glaze.Game.Copies := _root_.Glaze.Game.Fixed.Main.copies
theorem Fixed.recastCounts : _root_.Glaze.Game.RecastCounts := _root_.Glaze.Game.Fixed.Main.recastCounts
theorem Fixed.zeroRadiusFar : _root_.Glaze.Game.ZeroRadiusFar := _root_.Glaze.Game.Fixed.Main.zeroRadiusFar
theorem Fixed.priced : _root_.Glaze.Game.Priced := _root_.Glaze.Game.Fixed.Main.priced
theorem Fixed.priceFigures : _root_.Glaze.Game.PriceFigures := _root_.Glaze.Game.Fixed.Main.priceFigures
theorem Fixed.programsMeet : _root_.Glaze.Game.ProgramsMeet := _root_.Glaze.Game.Fixed.Main.programsMeet
theorem Fixed.sharpExists : _root_.Glaze.Game.SharpExists := _root_.Glaze.Game.Fixed.Main.sharpExists
theorem Fixed.twoWidthsMiss : _root_.Glaze.Game.TwoWidthsMiss := _root_.Glaze.Game.Fixed.Main.twoWidthsMiss
theorem Fixed.sampled : _root_.Glaze.Game.Sampled := _root_.Glaze.Game.Fixed.Main.sampled
theorem JointTest.redraws : _root_.JointTest.Redraws := _root_.JointTest.redraws
theorem JointTest.noncePrice : _root_.JointTest.NoncePrice := _root_.JointTest.noncePrice
theorem Fixed.normalSeries : _root_.Glaze.Game.NormalSeries := _root_.Glaze.Game.Fixed.Main.normalSeries
theorem Fixed.radiusSeries : _root_.Glaze.Game.RadiusSeries := _root_.Glaze.Game.Fixed.Main.radiusSeries
theorem Fixed.keepSeries : _root_.Glaze.Game.KeepSeries := _root_.Glaze.Game.Fixed.Main.keepSeries
theorem Fixed.newtonSteps : _root_.Glaze.Game.NewtonSteps := _root_.Glaze.Game.Fixed.Main.newtonSteps
theorem Fixed.seriesSharp : _root_.Glaze.Game.SeriesSharp := _root_.Glaze.Game.Fixed.Main.seriesSharp
theorem Fixed.startsExist : _root_.Glaze.Game.StartsExist := _root_.Glaze.Game.Fixed.Main.startsExist
theorem Fixed.massesPrinted : _root_.Glaze.Game.MassesPrinted := _root_.Glaze.Game.Fixed.Main.massesPrinted
theorem Fixed.codeMeets : _root_.Glaze.Game.CodeMeets := _root_.Glaze.Game.Fixed.Main.codeMeets
theorem All.seedsBesideDraws : _root_.Glaze.Game.All.Seeds := _root_.Glaze.Game.All.seeds
theorem All.around : _root_.Glaze.Game.All.Around := _root_.Glaze.Game.All.around_of _root_.Glaze.Game.OnEngine.Main.wireToIdealCoins _root_.Glaze.Game.Fixed.Main.sampled
theorem All.noDeal : _root_.Glaze.Game.All.Control.NoDeal := _root_.Glaze.Game.All.Control.noDeal

end Ml87.Glaze.Centred
