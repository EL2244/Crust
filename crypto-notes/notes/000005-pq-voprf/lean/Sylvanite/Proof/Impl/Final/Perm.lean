import Sylvanite.Spec.Code.Final.Perm
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Proof.Impl.HashPerm
import Sylvanite.Spec.Sponge.Data
import Sylvanite.Proof.Math.Sponge.Transfer
/-! The API over a random permutation in place of Keccak-f[1600]. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8) (twice : Bool)

variable {D id} in
theorem shipsKeccak (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec) : ShipsKeccak D id twice :=
  ((r _ Hashing.shake twice).some.play
    (fun q s => (Shake.sponge.under_fixed _ q s).trans (by rw [Shake.hash_keccak]; rfl)) _).trans
    ((r _ (Hashing.perm _) twice).some.play (Shake.sponge.under_fixed _) _).symm

end Sylvanite.Impl.Code
