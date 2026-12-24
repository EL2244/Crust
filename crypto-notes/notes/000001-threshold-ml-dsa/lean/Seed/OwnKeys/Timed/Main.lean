import Seed.OwnKeys.Timed.Proof
import Seed.OwnKeys.Timed.Witness
/-! # Late release in the secrecy game: top theorem -/
namespace Seed.OwnKeys.Timed
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
theorem late_secrecy [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd] :
    HiddenUntil (N := N) (V := V) (L := L) (Lb := Lb) x k := hiddenUntil x k
end Seed.OwnKeys.Timed
