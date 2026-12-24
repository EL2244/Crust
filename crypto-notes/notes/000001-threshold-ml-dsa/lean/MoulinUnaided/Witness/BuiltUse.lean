import MoulinUnaided.Whole.Pairwise.Store
import MoulinUnaided.Proof.EngineWitness.CtlSet
/-! # Ciphertexts between honest parties exist -/
namespace MoulinUnaided.Whole.Witness
open Pairwise.OnHosts Engine.Witness.Ctl

/-- Among the four honest parties of `four`, which is in bounds by `four_ok`, each slot under `2^24` long-term keys with `2^32` ciphertexts each has a use. -/
theorem use_built (s : Slot (G := four) ⟨2 ^ 24, 2 ^ 32⟩) : ∃ u : Use (G := four) ⟨2 ^ 24, 2 ^ 32⟩, u.slot = s :=
  ⟨⟨s, 0, 1, by decide⟩, rfl⟩

end MoulinUnaided.Whole.Witness
