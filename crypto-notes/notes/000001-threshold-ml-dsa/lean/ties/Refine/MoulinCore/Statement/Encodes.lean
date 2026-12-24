import Fips204.Statement.Model
import Refine.MoulinCore.Statement.Readings.Fips
/-! # The bytes of a signature are those of FIPS 204 -/
namespace Refine.MoulinCore
open Common Fips204
/-- The reading sigEncode, by which the ties that open it state the bytes of signatures, is Algorithm 26 of the folder Fips204 at
ML-DSA-65, for a challenge hash of 48 bytes (the standard's length, which the equation does not need), a response in
(-gamma1, gamma1] and at most 55 hints. It names no translated function. OnBytes composes it with the standard's Verify. -/
def Encodes : Prop := ∀ (ct : Bytes) (z : Vector R 5) (h : Vector R2 6), ct.length = 48 → Within (-ml65.gamma1) ml65.gamma1 z → weight h ≤ 55 →
  Moulin.sigEncode (toSig ct z h) = sigEncode ml65 ct z h
end Refine.MoulinCore
