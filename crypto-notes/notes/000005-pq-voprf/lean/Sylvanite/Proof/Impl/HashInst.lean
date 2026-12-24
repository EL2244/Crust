import Sylvanite.Spec.Code.HashInst
import Sylvanite.Proof.Impl.Shake
import Sylvanite.Proof.Math.Hash
/-! The hash layer of the code computes SHAKE256, and every function has a hash layer. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite
open Impl Hash Fips202

/-- The hash layer of the code computes SHAKE256. -/
theorem shipped_shake :
    ∃ H : Hashing shakeBlock, H.toHasher = @Hasher.sponge_rs Perm.keccak_rs := ⟨.shake, rfl⟩

/-- The code of src/sponge.rs, over any `f`, computes the sponge of `f`; over Keccak-f that is SHAKE256. -/
theorem shipped_sponge : (∀ f (P : Permuting f), ∃ H : Hashing (spongeBlock f),
    H.toHasher = @Hasher.sponge_rs P.toPerm) ∧ (∀ f, Nonempty (Permuting f)) ∧
    (∃ P : Permuting keccakState, P.toPerm = Perm.keccak_rs) ∧ spongeBlock keccakState = shakeBlock :=
  ⟨fun f _ => ⟨.sponge f, rfl⟩, fun f => ⟨.oracle f⟩, ⟨.keccak, rfl⟩, spongeBlock_keccak⟩

end Sylvanite
