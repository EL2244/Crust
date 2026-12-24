import Graupel.Proof.NoiseSplitConst
import Graupel.Proof.NoiseSplitGain
namespace Graupel.Proof.Noise.Walk.Main
theorem gain (hR : Ring) : Gain := gain_held hR.2.2.2.2.2
theorem figures : Figures := figures_held
theorem split (hR : Ring) : Split := split_held hR (gain hR)
theorem heads (hR : Ring) : Heads := heads_held hR (gain hR)
theorem dot : Dot := dot_held
theorem const (hR : Ring) (hD : Dual) : Const := const_held hR hD (gain hR) figures
theorem trace (hR : Ring) (hD : Dual) : Trace := ⟨gain hR, figures, split hR, heads hR, dot, const hR hD⟩
end Graupel.Proof.Noise.Walk.Main
