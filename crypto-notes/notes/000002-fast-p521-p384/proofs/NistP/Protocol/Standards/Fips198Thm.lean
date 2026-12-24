import NistP.Protocol.Standards.Fips180Thm
import Standards.Fips198.Lemmas

/-!
# `Hash.hmac` computes HMAC of RFC 2104 and FIPS 198-1
-/
namespace NistP.Tie
open Hash Standards Standards.Fips180

/-- For a function `f` of ours that agrees with a hash function `H` on the messages that `H` takes. -/
theorem hmac_eq (H : Hash) {f : Bytes → Bytes} (hf : ∀ m h, toLib (f m) = H (toLib m) h) (K text : Bytes) (h) :
    toLib (hmac f H.B K text) = Rfc2104.HMAC H (toLib K) (toLib text) h := by
  have step (m M h) (e : toLib m = M) : toLib (f m) = H M h := by subst e; exact hf ..
  have short (K : Bytes) (h) : toLib (f ((K ++ zeros (H.B - K.length)).map (· ^^^ 0x5c) ++ f ((K ++ zeros (H.B - K.length)).map (· ^^^ 0x36) ++ text))) =
      Rfc2104.HMAC.short H (toLib K) (toLib text) h := by
    have pad (c : UInt8) : toLib ((K ++ zeros (H.B - K.length)).map (· ^^^ c)) = Rfc2104.padded H.B (toLib K) c.toBitVec := by
      simp [toLib, Rfc2104.padded, zeros]
    rw [Rfc2104.HMAC.short_eq]
    exact step _ _ _ (by rw [toLib_append, pad, step _ _ _ (by rw [toLib_append, pad])]; rfl)
  have := H.sizes
  simp only [hmac, Rfc2104.HMAC, length_toLib]
  split
  · have e := hf K h.1
    rw [short (f K) ⟨by rw [e, Vector.length_toList]; omega, h.2⟩]; simp only [e]
  · exact short ..

/-- STATUS: `Hash.hmacSha512` and `Hash.hmacSha384` are HMAC as FIPS 198-1 (Table 1) defines it, over SHA-512 and SHA-384 of FIPS 180-4 with `B = 128`
and `L` = 64 and 48, for all keys and texts of whole bytes within the bounds of FIPS 198-1, 2.3: `2^128` bits for a key, and a block less for a text. -/
theorem hmacSha_eq (K text : Bytes) (hK : 8 * K.length < 2 ^ 128) (h : 8 * text.length < 2 ^ 128 - 8 * 128) :
    bitsOfBytesMsb (toLib (hmacSha512 K text)) =
      Fips198.HMAC (B := 128) (L := 64) bitsMsb (@SHA512) (bitsOfBytesMsb (toLib K)) (bitsOfBytesMsb (toLib text)) ∧
    bitsOfBytesMsb (toLib (hmacSha384 K text)) =
      Fips198.HMAC (B := 128) (L := 48) bitsMsb (@SHA384) (bitsOfBytesMsb (toLib K)) (bitsOfBytesMsb (toLib text)) :=
  have lin (x y : Byte) : bitsMsb (x ^^^ y) = bitsMsb x ^^^ bitsMsb y := by ext; simp
  have h' : (toLib K).length < 2 ^ 125 ∧ 128 + (toLib text).length < 2 ^ 125 := by simp only [length_toLib]; omega
  ⟨(congrArg _ (hmac_eq SHA512.bytes sha512_bytes K text h')).trans (Fips198.HMAC_eq_Rfc2104 lin SHA512.bytes (@SHA512)
      (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb (n := 64) _).symm) ..).symm,
    (congrArg _ (hmac_eq SHA384.bytes sha384_bytes K text h')).trans (Fips198.HMAC_eq_Rfc2104 lin SHA384.bytes (@SHA384)
      (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb (n := 48) _).symm) ..).symm⟩

end NistP.Tie
