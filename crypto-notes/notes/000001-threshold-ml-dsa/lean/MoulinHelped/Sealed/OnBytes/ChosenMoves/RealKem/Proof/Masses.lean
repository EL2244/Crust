import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Spread
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Needs
/-! # The mass of one ciphertext -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
theorem masses : Masses := fun _ K h => ⟨fun x => (spreads K x).toReal, fun x => ⟨ENNReal.toReal_nonneg, sent_le h x⟩, (meanR_spreads K).le⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
