import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Twin
import Ml87.Glaze.Common.Tools.Same
-- A copy of `MoulinUnaided.Proof.EngineWire.Advance`, cut to what is used here, with no constant changed.
/-! # Coin programs under bind and map -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G}

theorem ofCoins_seq {Q : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem ofCoins_fmap {Q : Type} {R : Q → Type} (f : β → γ) (p : Coin.Prog Q R β) : ofCoins (f <$> p) = f <$> ofCoins p :=
  ofCoins_seq p _
end MoulinUnaided.EngineWire
