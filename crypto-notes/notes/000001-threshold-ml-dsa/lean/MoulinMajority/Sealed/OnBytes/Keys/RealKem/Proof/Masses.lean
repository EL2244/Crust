import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Spread
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Needs
/-! # The mass of one ciphertext -/
namespace MoulinMajority.Sealed.OnBytes.Keys.RealKem
theorem masses : Masses := fun _ K h => ⟨fun x => (spreads K x).toReal, fun x => ⟨ENNReal.toReal_nonneg, sent_le h x⟩, (meanR_spreads K).le⟩
end MoulinMajority.Sealed.OnBytes.Keys.RealKem
