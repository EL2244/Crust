import Refine.MoulinCore.Proof.Fips.OnBytesMet
namespace Refine.MoulinCore

/-- The ties' encoding of signatures is that of FIPS 204. -/
theorem encodes : Encodes := Standard.encodes
/-- The decoder is the standard's, and two calls of the crate meet Verify_internal on bytes. -/
theorem onBytes : OnBytes := Bytewise.onBytes
/-- Witness and control for onBytes. -/
theorem onBytesMet : OnBytesMet := onBytes_met
end Refine.MoulinCore
