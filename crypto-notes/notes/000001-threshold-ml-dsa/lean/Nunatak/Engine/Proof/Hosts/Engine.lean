import Nunatak.Engine.Proof.Hosts.Defs
/-! # The engine is the engine over its own operations -/
noncomputable section
namespace Nunatak.Engine
open Classical Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- The engine over a hook is the engine over the hook's operations. -/
theorem engine_eq_engineWith (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (piece : Party → ModPair) :
    engine h A c piece = engineWith c (Ops.ofHook h A c piece) := by
  funext x u
  obtain ⟨z, s⟩ := u
  rcases x with y | x
  · rfl
  · cases x with
    | sign x => cases x <;> rfl
    | _ => rfl
end Nunatak.Engine
