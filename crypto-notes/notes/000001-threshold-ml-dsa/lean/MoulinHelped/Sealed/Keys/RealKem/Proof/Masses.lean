import MoulinHelped.Sealed.Keys.RealKem.Proof.Spread
import MoulinHelped.Sealed.Keys.RealKem.Proof.Needs
/-! # The mass of one ciphertext -/
namespace MoulinHelped.Sealed.Keys.RealKem
theorem masses : Masses := fun _ K h => ⟨fun x => (spreads K x).toReal, fun x => ⟨ENNReal.toReal_nonneg, sent_le h x⟩, (meanR_spreads K).le⟩
end MoulinHelped.Sealed.Keys.RealKem
