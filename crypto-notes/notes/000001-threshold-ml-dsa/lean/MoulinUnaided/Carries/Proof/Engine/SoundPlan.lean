import Moulin.Proof.Engine.SoundPlan
import MoulinUnaided.Carries.Proof.Model.Rules
open Common
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

variable (D : Scene G) (V : Field G → O) (w : Part G → O)

variable (pr : Fin 3 → Fin 256 → ℤ) (cells : Fin 192 → Cell → Fq) (seen : List (Form × Fq))

def FlowC : Prop := Fraction → Core → FirstCoin → SecondCoin → ThirdCoin → Total → Drawn → SoundnessC
end Moulin.Engine.Sound
