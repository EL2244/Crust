import Refine.MoulinMajorityFull.Proof.FipsSig
import Shared.Games.Signatures.Standard
/-! # sigEncode, and the signature that its bytes hold -/
open Common Shared.Games.Strong.HintBytes Shared.GamesMoulin.Strong
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset Shared.Games Shared.Games.Strong Shared.Games.Strong.Format

/-- sigEncode of FIPS 204 (Algorithm 26). -/
def sigEncode (s : Sig) : Bytes :=
  Fips204.sigEncode Fips204.ml65 s.ct (Standard.polys (centred s.z)) (Standard.polys s.h)

theorem sigEncode_length {s : Sig} (h : s.ct.length = 48) : (sigEncode s).length = 3309 := SigBytes.encode_length h ..
theorem sigEncode_eq {s : Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : sigEncode s = SigBytes.sigBytes s := SigBytes.encode_eq h hz hc
/-- Decoding reads the bytes of a signature back. -/
theorem sigOf_sigEncode {s : Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : sigOf (sigEncode s) = some s := sigEncode_eq h hz hc ▸ SigBytes.decode_sigBytes h hz hc
end Refine.MoulinMajorityFull
