import Fips.Keccak
import Keccak.Lanes
/-! The oracle Keccak on lanes. -/
namespace Threshold.Keccak
export _root_.Keccak (State lane lanes rotl theta offsets rho pi chi rc roundConstant iota round f byte xorByte xorBlock pad pad_eq
  absorb sponge)

def stream : Dom → Bytes → Nat → Nat
  | .shake128, M => sponge 168 0x1F M
  | .shake256, M => sponge 136 0x1F M
  | .cshake, M => sponge 136 0x04 (cshakePrefix ++ M)

theorem cshakePrefix_eq : cshakePrefix = [1, 136, 1, 0, 1, 8 * custom.length] ++ custom ++ List.replicate (130 - custom.length) 0 := by
  decide +kernel
theorem prefix_length : cshakePrefix.length = 136 := by rw [cshakePrefix_eq]; decide +kernel
theorem prefix_lt : ∀ x ∈ cshakePrefix, x < 256 := by rw [cshakePrefix_eq]; decide +kernel

open Standards Fips202 Sp800185 _root_.Keccak in
theorem oracle_val (d : Dom) (M : Bytes) (j : Nat) (i : Fin 64) : (keccakOracle (d, M, j) i).val = stream d M (64 * j + i) := by
  cases d
  · exact shake256_eq ..
  · exact shake128_eq ..
  · have e : bytepad (encode_string [] (by decide +kernel) ++ encode_string (bits custom) (by decide +kernel)) 136
        (by decide +kernel) = bits cshakePrefix := by rw [cshakePrefix_eq]; decide +kernel
    have n : ¬(([] : Bits) = [] ∧ bits custom = []) := by decide +kernel
    rw [stream, ← octet_eq (by decide) (by decide), keccakOracle]
    refine congrArg (fun F => (octet F _).val) (funext fun L => ?_)
    rw [cSHAKE256, if_neg n, e, show bits (cshakePrefix ++ M) = bits cshakePrefix ++ bits M by
      rw [bits, OnLists.bytes, List.map_append, Agree.Keccak.bits_append]; rfl, KECCAK]
    congr 1
theorem oracle_eq (d : Dom) (M : Bytes) (j : Nat) (i : Fin 64) : keccakOracle (d, M, j) i = .ofNat 256 (stream d M (64 * j + i)) :=
  Fin.ext (by rw [← oracle_val]; exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm)
end Threshold.Keccak
