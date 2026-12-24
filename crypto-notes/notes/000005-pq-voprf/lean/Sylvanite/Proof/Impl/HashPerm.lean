import Sylvanite.Spec.Code.HashPerm
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Sponge.Shake
/-! The code of src/keccak.rs computes `Shake.keccakPerm`, and `Hashing.over` with it is the hash layer of the code. -/
open sylvanite_core

namespace Sylvanite

/-- The code of src/keccak.rs computes `Shake.keccakPerm`. -/
@[reducible] def Permuting.keccakPerm : Permuting (Shake.onLanes Shake.keccakPerm) where
  toPerm := Perm.keccak_rs
  f1600_spec := Shake.onLanes_keccak ▸ Permuting.keccak.f1600_spec
  f1600x4_spec := Shake.onLanes_keccak ▸ Permuting.keccak.f1600x4_spec

/-- Over it, `Hashing.over` is the hash layer of the code. -/
theorem Hashing.over_keccak :
    (Hashing.over _ Permuting.keccakPerm).toHasher = Hashing.shake.toHasher := rfl

end Sylvanite
