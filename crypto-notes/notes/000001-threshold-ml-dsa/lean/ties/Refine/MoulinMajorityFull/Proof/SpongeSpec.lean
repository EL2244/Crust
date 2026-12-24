import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Refine.MoulinMajorityFull.Proof.StreamXof
import Moulin.Proof.Members.Game
/-! # SHA3-512, the two SHAKEs, cSHAKE256 and KMACXOF256

The five functions are those of Fips204.Statement.Keccak, which takes them from note 000014. Inputs are whole bytes, and an
output is a sequence that a caller reads to any length. Main.BaseWitnessSpec states the first bytes of five known
answers. -/
namespace Refine.MoulinMajorityFull.Keccak
open Common (Bytes Dig)
open Refine.MoulinMajorityFull.Keccak.Spec (keccakF readByte xorBlock encodeString bytepad)

/-- A state of Keccak-f[1600]. -/
abbrev State := Spec.State
export Fips204.Keccak (pad absorb sponge)

/-- SHA3-512. -/
@[irreducible] def sha3 (M : Bytes) : Dig := fun i => (Fips204.Keccak.sha3 64 M).getD i 0
@[irreducible] def shake128 (M : Bytes) : Xof := Fips204.Keccak.shake128 M
@[irreducible] def shake256 (M : Bytes) : Xof := Fips204.Keccak.shake256 M
/-- cSHAKE256 on the input X, with the function name N and the customization string S. -/
@[irreducible] def cshake256 (N S X : Bytes) : Xof := Fips204.Keccak.cshake256N N S X
/-- KMACXOF256 under the key K on the input X, with the customization string S. -/
@[irreducible] def kmacxof256 (K X S : Bytes) : Xof := Fips204.Keccak.kmacXof256 K X S

/-! The forms on the sponge, by which rw and simp unfold the five names. -/

theorem sha3_form (M : Bytes) : sha3 M = fun i : Fin 64 => sponge 72 0x06 M i := by
  unfold sha3; funext i; rw [Fips204.Keccak.sha3, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem shake128_form (M : Bytes) : shake128 M = sponge 168 0x1F M := by unfold shake128; rw [Fips204.Keccak.shake128]
theorem shake256_form (M : Bytes) : shake256 M = sponge 136 0x1F M := by unfold shake256; rw [Fips204.Keccak.shake256]
theorem cshake256_form (N S X : Bytes) : cshake256 N S X =
    if N = [] ∧ S = [] then shake256 X else sponge 136 0x04 (bytepad (encodeString N ++ encodeString S) 136 ++ X) := by
  unfold cshake256 shake256; rw [Fips204.Keccak.cshake256N]
theorem kmacxof256_form (K X S : Bytes) : kmacxof256 K X S =
    cshake256 (MoulinMajority.text "KMAC") S (bytepad (encodeString K) 136 ++ X ++ [0, 1]) := by
  unfold kmacxof256 cshake256
  rw [Fips204.Keccak.kmacXof256, Fips204.Keccak.rightEncode, show MoulinMajority.text "KMAC" = [0x4B, 0x4D, 0x41, 0x43] by decide +kernel]
  rfl
attribute [eqns sha3_form] sha3
attribute [eqns shake128_form] shake128
attribute [eqns shake256_form] shake256
attribute [eqns cshake256_form] cshake256
attribute [eqns kmacxof256_form] kmacxof256

end Refine.MoulinMajorityFull.Keccak
