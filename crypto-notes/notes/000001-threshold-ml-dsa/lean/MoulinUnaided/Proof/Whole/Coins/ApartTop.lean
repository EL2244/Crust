import Common.Hops.Proof.PassMeets
import Quantum.Lemmas.All
import MoulinUnaided.Proof.Whole.Coins.ApartRule
noncomputable section
namespace Shared.Gauss
open Common
theorem joint_bounds : Joint := by
  intro I Q α R o A q d h hA k n
  obtain ⟨h1, h2⟩ := (Hop.Pass.meets I Q α R o).2 A q d h hA k n
  refine ⟨fun μ hμ => ⟨(h1 μ hμ).1, (h1 μ hμ).2.1, ?_, (h1 μ hμ).2.2.2⟩, h2⟩
  obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := Quantum.allClaims'
  obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
  rw [← e]
  simpa [joint] using Quantum.apartRule _ _ _ _ _ 1 q d h (caps hA) k n μ hμ
end Shared.Gauss
