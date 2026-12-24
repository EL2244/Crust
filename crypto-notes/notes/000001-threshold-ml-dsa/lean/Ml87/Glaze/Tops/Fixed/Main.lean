import Ml87.Glaze.Game.Fixed.Series
import Ml87.Glaze.JointTest.Redraw.Main
import Ml87.Glaze.Game.Engine.Main
import Ml87.Glaze.Game.Proof.Engine.All
import Ml87.Glaze.Game.Witness.All
/-! # Glaze at ML-DSA-87: samplers in fixed point, and the engine, the seeds and the samplers around each bound -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Fixed.redrawn : Game.Redrawn := Game.Fixed.Main.redrawn
theorem Fixed.copies : Game.Copies := Game.Fixed.Main.copies
theorem Fixed.recastCounts : Game.RecastCounts := Game.Fixed.Main.recastCounts
theorem Fixed.zeroRadiusFar : Game.ZeroRadiusFar := Game.Fixed.Main.zeroRadiusFar
theorem Fixed.priced : Game.Priced := Game.Fixed.Main.priced
theorem Fixed.priceFigures : Game.PriceFigures := Game.Fixed.Main.priceFigures
theorem Fixed.programsMeet : Game.ProgramsMeet := Game.Fixed.Main.programsMeet
theorem Fixed.sharpExists : Game.SharpExists := Game.Fixed.Main.sharpExists
theorem Fixed.sampled : Game.Sampled := Game.Fixed.Main.sampled
theorem JointTest.redraws : _root_.JointTest.Redraws := _root_.JointTest.redraws
theorem JointTest.noncePrice : _root_.JointTest.NoncePrice := _root_.JointTest.noncePrice
theorem Fixed.normalSeries : Game.NormalSeries := Game.Fixed.Main.normalSeries
theorem Fixed.radiusSeries : Game.RadiusSeries := Game.Fixed.Main.radiusSeries
theorem Fixed.keepSeries : Game.KeepSeries := Game.Fixed.Main.keepSeries
theorem Fixed.newtonSteps : Game.NewtonSteps := Game.Fixed.Main.newtonSteps
theorem Fixed.seriesSharp : Game.SeriesSharp := Game.Fixed.Main.seriesSharp
theorem Fixed.startsExist : Game.StartsExist := Game.Fixed.Main.startsExist
theorem Fixed.massesPrinted : Game.MassesPrinted := Game.Fixed.Main.massesPrinted
theorem Fixed.codeMeets : Game.CodeMeets := Game.Fixed.Main.codeMeets
theorem All.seedsBesideDraws : Game.All.Seeds := Game.All.seeds
theorem All.around : Game.All.Around := Game.All.around_of Game.OnEngine.Main.wireToIdealCoins Game.Fixed.Main.sampled
theorem All.smallTerms : Game.All.Figure := Game.All.figure
theorem All.noDeal : Game.All.Control.NoDeal := Game.All.Control.noDeal

end Ml87.Glaze
