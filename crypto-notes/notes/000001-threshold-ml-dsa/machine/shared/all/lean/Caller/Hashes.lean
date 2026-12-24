import Caller.Base
import Fips.Lanes
import OnLists.BaseEq
import Standards.Rfc2104.Lemmas
/-! The hashes of the tests, on lanes. -/
namespace Threshold.Caller
open Standards OnLists

theorem sha3_eq (M : List Nat) : sha3 M = (List.range 64).map (Keccak.sponge 72 0x06 M) := by
  rw [Keccak.map_sponge (by decide) (by decide), sha3]; unfold Fips202.SHA3_512 Fips202.KECCAK; congr 2
theorem digest_eq (M : List Nat) : digest M = (List.range 64).map (Keccak.sponge 136 0x1F M) := by
  rw [Keccak.map_sponge (by decide) (by decide), digest]; unfold Fips202.SHAKE256 Fips202.KECCAK; congr 2
theorem hmac_eq {K : List Nat} (h : K.length = 64) (M : List Nat) :
    hmac K M = sha3 ((K ++ List.replicate 8 0).map (· ^^^ 0x5c) ++ sha3 ((K ++ List.replicate 8 0).map (· ^^^ 0x36) ++ M)) := by
  have p (c : Nat) : bytes ((K ++ List.replicate 8 0).map (· ^^^ c)) = Rfc2104.padded 72 (bytes K) (.ofNat 8 c) := by
    simp [Rfc2104.padded, bytes, h, BitVec.ofNat_xor, Function.comp_def]
  rw [hmac, Rfc2104.HMAC, dif_neg (by simp [h, Fips202.SHA3_512.B]), Rfc2104.HMAC.short_eq]
  simp only [sha3, _root_.Keccak.bits, bytes_append, bytes_nats, p]; rfl
theorem hmac_bytes (K M : List Nat) : ∀ v ∈ hmac K M, v < 256 := by unfold hmac; exact nats_lt _
end Threshold.Caller
