import Refine.MoulinMajorityFull.Proof.SpongeKnownLongA
import Refine.MoulinMajorityFull.Proof.SpongeKnownLongB
import Refine.MoulinMajorityFull.Proof.SpongeKnownLongC
open MoulinMajority
namespace Refine.MoulinMajorityFull.Keccak.Known
open Refine.MoulinMajorityFull.Keccak.Spec (keccakF)

theorem long_zero (r : Fin 6) (s : Fin 5) : 256 ≤ (Common.ExpandA.taken (entryOut (0, r, s))).length := by
  fin_cases r
  exacts [of_long (long_0 s), of_long (long_1 s), of_long (long_2 s), of_long (long_3 s), of_long (long_4 s), of_long (long_5 s)]
theorem full_zero : Fips.Full fun i => shake256 (List.replicate 48 0) i := of_full (by decide) (by decide +kernel)
theorem keccak_eq : keccakF = fun A => state (fast (A.toList.map BitVec.toNat)) := funext fun A => by
  rw [← (fast_eq _ (by simp)).1, state_list]
theorem sha3_empty : (List.ofFn (sha3 [])).take 8 = [0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5] := by
  rw [sha3, Fips204.Keccak.sponge_fun]; beta_reduce; unfold absorb; rw [keccak_eq]; decide +kernel
theorem shake128_empty : (shake128 []).first 8 = [0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d] := by
  rw [shake128, Fips204.Keccak.sponge_fun]; beta_reduce; unfold absorb; rw [keccak_eq]; decide +kernel
theorem shake256_empty : (shake256 []).first 8 = [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13] := by
  rw [shake256, Fips204.Keccak.sponge_fun]; beta_reduce; unfold absorb; rw [keccak_eq]; decide +kernel
theorem cshake_sample : (cshake256 [] (text "Email Signature") [0, 1, 2, 3]).first 8 = [0xd0, 0x08, 0x82, 0x8e, 0x2b, 0x80, 0xac, 0x9d] := by
  rw [cshake256, if_neg (by decide), Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
  rw [Fips204.Keccak.sponge_fun]; beta_reduce; unfold absorb; rw [keccak_eq]; decide +kernel
theorem kmac_sample : (kmacxof256 ((List.range 32).map fun i => .ofNat 256 (0x40 + i)) [0, 1, 2, 3]
    (text "My Tagged Application")).first 8 = [0x17, 0x55, 0x13, 0x3f, 0x15, 0x34, 0x75, 0x2a] := by
  rw [kmacxof256, cshake256, if_neg (by decide), Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
  rw [Fips204.Keccak.sponge_fun]; beta_reduce; unfold absorb; rw [keccak_eq]; decide +kernel
end Refine.MoulinMajorityFull.Keccak.Known
