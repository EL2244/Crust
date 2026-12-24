import Glaze.Game.Witness.Keys
import MoulinUnaided.Witness.JoinedWhole
/-! # A PRF on all inputs of the engine on keys, built -/
noncomputable section
namespace Glaze.Game.OnKeys.Witness
open MoulinUnaided MoulinUnaided.EngineWire

/-- **Each set-up has tools with keys and tags of 32 bytes and a PRF on all inputs.** The hash and the PRF are constant, which shows only that the
types are not empty. -/
theorem widest_met (G : Moulin.Engine.Setup) : ∃ (Φ : Suite G) (Ψ : Wider Φ), Φ.K = (Fin 32 → Fin 256) ∧ Φ.Tag = (Fin 32 → Fin 256) ∧
    Nonempty (Widest Ψ) :=
  let Φ : Suite G := ⟨Fin 32 → Fin 256, Fin 32 → Fin 256, Fin 512 → ZMod 2, .ofBijective _ EngineWire.Witness.digits_bijective, 0, fun _ _ => default⟩
  let ⟨Ψ⟩ := JoinedWhole.Witness.meets.1 G Φ
  ⟨Φ, Ψ, rfl, rfl, exists' G Φ Ψ⟩
end Glaze.Game.OnKeys.Witness
