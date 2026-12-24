import Sylvanite.Spec.Code.Final.SpecVals
import Sylvanite.Spec.Traced.AnyPerm
import Sylvanite.Spec.Traced.Final.Claims
import Sylvanite.Spec.Code.HashPerm
import Sylvanite.Spec.Sponge.QClaims
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.Math.Final.SecureSuites
/-! The API with its traces, those of sponge.rs included, over a permutation in place of Keccak-f[1600]. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Hash Fips202
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (id : U8) (o : Mode)

/-- `π` answers the calls of Keccak-f, and each call shows the steps of keccak.rs. -/
noncomputable def tracedPerm (π : Shake.State → Shake.State) : Scheme Bytes (RB Bytes Block) Seen :=
  modeOn (Hashing.perm π) (Perms.any (Perm.oracle (Shake.onLanes π))).traces id o D.specL

/-- The code, with its traces. -/
noncomputable def tracedShipped : Scheme Bytes (RB Bytes Block) Seen :=
  modeOn Hashing.shake Of.shake.tr id o D.specL

/-- The games when `π` is uniformly random. -/
noncomputable def tracedPermPlay : Play Rpm Seen := Shake.sponge.play (tracedPerm D id o ·) D.good

/-- The code plays the games, traces included, as `tracedPerm` does at Keccak-f, against
classical and quantum adversaries. -/
def ShipsTraced : Prop :=
  (tracedShipped D id o).play D.good (Shake.sponge.under Shake.keccakPerm) =
    (tracedPerm D id o Shake.keccakPerm).play D.good (Shake.sponge.under Shake.keccakPerm) ∧
  ∀ W, (tracedShipped D id o).play D.good (Shake.sponge.qunder W Shake.keccakPerm) =
    (tracedPerm D id o Shake.keccakPerm).play D.good (Shake.sponge.qunder W Shake.keccakPerm)

/-- The program that completes the leakage of the specification to these traces. -/
noncomputable abbrev completeP := @completeIn Dict.sponge

/-- The code, and the code over any permutation, refine the specification with its leakage
completed, as `tracedIn` does at `Dict.sponge` (`TracedRefines`). -/
def RefinesTraced (cx : params_ctx.Ctx) (lo hi c : ℕ) : Prop :=
  let S := D.specL.addLeak (completeP cx P lo hi c o)
  Nonempty ((tracedShipped D cx.s.id o).Refines S shakeBlock) ∧
    ∀ π, Nonempty ((tracedPerm D cx.s.id o π).Refines S (Shake.sponge.hash π))

end Sylvanite.Impl.Code
