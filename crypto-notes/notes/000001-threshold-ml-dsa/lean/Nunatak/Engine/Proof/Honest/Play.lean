import Nunatak.Engine.Proof.Hosts.Defs
import Nunatak.Engine.Proof.Honest.Run
/-! # The engine's operations when both signers of a batch are honest

`Ops.play` is the engine over the computations of a run, and `Ops.honest` takes `Play.dealer` or `Play.quiet` for a run whose
other signer is honest, and the engine's own computation for a run whose other signer is corrupt. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}
variable (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
/-- **The engine's operations over the computations `π`** of the runs whose other signer is honest, with the pieces `pc` that
the honest dealer reads. All else is as in the engine over the hook. -/
def Ops.play (pc : Party → ModPair) : Ops F M W Q R σ :=
  { Ops.ofHook h A c pc with
    part := fun i r rq sd x mac u => do
      let (seed, z, s) ← h.seedsZ c rq sd u.1 u.2
      (π.pick c r).partAfter h A c ((π.pick c r).view seed) i r rq sd x mac z s
    take := fun i r b u =>
      match r.request, r.sid, r.st.part with
      | some rq, some sd, some P =>
        if ¬ r.st.failed ∧ ¬ r.done then do
          let (seed, z, s) ← h.seedsZ c rq sd u.1 u.2
          (π.pick c r).takeAfter h A c ((π.pick c r).view seed) seed i r rq sd P b z s
        else pure (none, u)
      | _, _, _ => pure (none, u) }
/-- **The engine's operations with two honest signers on shapes**: a run whose other signer is honest computes as
`Play.dealer` if a party is corrupt (then it is the dealer), and as `Play.quiet` if none is. -/
def Ops.honest (pc : Party → ModPair) : Ops F M W Q R σ :=
  Ops.play (if c.active then Play.dealer else Play.quiet) h A c pc
end Engine
end Nunatak.Engine
