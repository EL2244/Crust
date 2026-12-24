import Rime.Estimates.Repair.Proof.KeyGeneration.OpenGuess
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
theorem opens (tl : Tools) : Opens := fun _ _ c C' ld _ B _ _ fit hv hM =>
  ⟨Opening.factor_hop C' ld c B tl fit hv hM, Opening.guess_hop fit c B hM⟩
end Rime.Estimates.Repair.Still.Keygen
