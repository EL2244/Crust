import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Spread
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Needs
/-! # The mass of one ciphertext -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.RealKem
theorem masses : Masses := fun _ K h => ⟨fun x => (spreads K x).toReal, fun x => ⟨ENNReal.toReal_nonneg, sent_le h x⟩, (meanR_spreads K).le⟩
end MoulinMajority.Sealed.OnBytes.Chosen.RealKem
