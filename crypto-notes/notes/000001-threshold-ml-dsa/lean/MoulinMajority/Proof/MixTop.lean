import Quantum.Lemmas.All
import MoulinMajority.Proof.MixRule
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common Quantum

theorem claim : Claim := by
  intro I Q α R o A q d h hA k n
  obtain ⟨⟨-, -, -, -, fr, -⟩, -, ⟨hide, -, -, -, -, search, -⟩, ⟨-, fresh, factor, -⟩, -, -⟩ := allClaims'
  obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
  replace caps := caps hA
  rw [← e]
  refine ⟨fun μ hμ => ⟨?_, ?_, ?_, fun m => ?_⟩, fun M hM => ?_⟩
  · simpa [mixed, Gains.quantum] using hide _ _ _ _ _ 1 q d h caps k n μ
  · simpa [mixed, Gains.quantum] using search _ _ _ _ _ 1 q d h caps k n μ
  · simpa [mixed] using mix_looks Bool _ _ A.framed (Frame.mark o) 1 q d h caps k n μ hμ
  · simpa [mixed, Gains.quantum] using fresh _ _ _ _ 1 q d h caps k n m μ hμ
  · simpa [mixed, Gains.quantum] using factor _ _ _ _ 1 q d h caps k n M hM

end MoulinMajority.Mix
