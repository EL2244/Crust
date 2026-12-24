import MoulinHelped.Witness.FastControls.AlgFacts
import MoulinHelped.Witness.FastControls.Base
import MoulinHelped.Witness.FastControls.Curve
import MoulinHelped.Witness.FastControls.Easy
namespace MoulinHelped.Fast.Ablation
theorem controls : Controls :=
  ⟨onePad, noFactor, noT34, baseOnly, sharedGuards, fewSeats, formedAfter, noBlind, tooMany⟩
end MoulinHelped.Fast.Ablation
