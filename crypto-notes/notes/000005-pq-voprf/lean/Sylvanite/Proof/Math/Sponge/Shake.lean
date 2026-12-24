import Sylvanite.Spec.Lemmas.Math.Sponge.Shake
import Sylvanite.Spec.Sponge.Keccak
import Sylvanite.Spec.Lemmas.Math.SpongeKeccak
import Sylvanite.Proof.Math.Hash
/-! Over Keccak-f, `Shake.sponge` hashes as the first block of SHAKE256, and its capacity has 2^512 values. -/
namespace Sylvanite.Shake
open Fips202 Hash

theorem onLanes_keccak : onLanes keccakPerm = keccakState := by
  funext s; simp [onLanes, keccakPerm, keccak]

/-- Over Keccak-f the sponge is the first block of SHAKE256. -/
theorem hash_keccak : sponge.hash keccakPerm = shakeBlock := by
  rw [← spongeBlock_onLanes, onLanes_keccak, spongeBlock_keccak]

theorem card_cap : Fintype.card Cap = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    Nat.card_congr (BitVec.equivFin (m := 64)).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul]

end Sylvanite.Shake
