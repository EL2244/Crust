import Common.Hops.Proof.PassMeets
import Graupel.Proof.Lemmas.All
import Graupel.Proof.MixedCollide
import Graupel.Proof.MixedFactor
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Mixed
open Common Quantum

theorem meets : Meets := fun I Q α R o A q d h hA => by
  obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := allClaims''
  obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
  have old := (Hop.Pass.meets _ _ _ _ o).2 A q d h hA
  refine ⟨fun k n => ⟨fun μ hμ => ?_, (old k n).2⟩, fun k n => ?_⟩
  · obtain ⟨a, b, -, c⟩ := (old k n).1 μ hμ
    refine ⟨a, b, ?_, c⟩
    rw [← e]
    simpa [mixed] using collideMixed _ _ _ _ _ 1 q d h (caps hA) k n μ hμ
  · have := factorMixed _ _ _ _ 1 q d h (caps hA) k n (2 ^ 512) (by positivity)
    rw [e] at this
    simpa only [part, Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat] using this
end Graupel.Proof.Mixed
