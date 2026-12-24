import MoulinHelped.Live.Proof.Attempt
import MoulinHelped.Live.Gap
import MoulinHelped.Live.Accept
import MoulinHelped.Live.Rest
/-! # How often an honest attempt is accepted or too long, in helped Moulin -/
open MoulinMajority
namespace MoulinHelped.Live.Main
open MoulinHelped.Live
theorem narrow_chains : NarrowChains := narrowChains
theorem blurred_proxy : BlurredProxy := blurredProxy
theorem figure : Figure := Live.figure
theorem figure_redrawn : FigureRedrawn := figureRedrawn
theorem accepts_often : AcceptsOften := acceptsOften
theorem gap_figure : GapFigure := Live.gapFigure
theorem one_attempt : OneAttempt := oneAttempt
theorem hints_fit_at_zero : HintsFitAt (1 / 2 ^ 18) 0 0 := hintsFitAt_zero
theorem rest_tail : RestTail := restTail
theorem rest_tail_task : RestTailTask := restTailTask
end MoulinHelped.Live.Main
