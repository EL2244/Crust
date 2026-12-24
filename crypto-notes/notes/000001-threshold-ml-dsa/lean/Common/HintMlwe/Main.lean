import Common.HintMlwe.Proof.World
import Common.HintMlwe.Witness.Figures
import Common.Tools.ChallengeSpectrum
/-! # From Hint-MLWE to MLWE with a rounded continuous secret: the theorems -/
namespace Common.HintMlwe

theorem toRounded : HintToRounded := bridge spectrum blockBound
theorem inWorld : HintMlweToRounded := toWorld toRounded
theorem figures : HintFigures := figures_hold

end Common.HintMlwe
