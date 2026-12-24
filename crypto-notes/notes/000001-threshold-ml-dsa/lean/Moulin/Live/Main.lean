import Moulin.Live.Proof.Figure
import Moulin.Live.Proof.Lifted
import Moulin.Live.Proof.GapFigure
/-! # How often an honest response is too long: the claims -/
namespace Moulin.Live.Main
open scoped Classical
open Moulin.Live
theorem source_mgf : SourceMgf := sourceMgf_le
theorem mixed_mgf : MixedMgf := mixedMgf_le
theorem figure : Figure := Live.figure
theorem long_tail_with : LongTailWith := longTailWith
theorem figure_with : FigureWith := figureWith
theorem sampled_proxy : SampledProxy := sampledProxy
theorem figure_summed : FigureSummed := figureSummed
theorem join : Join := Live.join
theorem lifted : Lifted := Live.lifted
theorem long_tail : LongTail := longTail
theorem sampled_proxy_second : SampledProxySecond := sampledProxySecond
theorem gap_tail : GapTail := gapTail
theorem gap_picked : GapPicked := gapPicked
theorem gap_figure : GapFigure := gapFigure
theorem gap_figure_unaided : GapFigureUnaided := gapFigureUnaided
theorem gap_join : GapJoin := gapJoin
theorem no_pick : NoPick := noPick
theorem filter_share : (Common.Challenge.ball 49).card * (20301 / 319005 : ℝ) ≤
    ((Common.Challenge.ball 49).filter fun c => Moulin.Filter c).card := Live.filter_share
end Moulin.Live.Main
