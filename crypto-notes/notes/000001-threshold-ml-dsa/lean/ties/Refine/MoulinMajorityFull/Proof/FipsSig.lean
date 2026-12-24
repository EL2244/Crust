import Shared.Games.Signatures.SpecMoulin
/-! # The signature that bytes hold -/
open Common
namespace Refine.MoulinMajorityFull

/-- sigDecode of FIPS 204 (Algorithms 27 and 21) on 3,309 bytes, and none on another length. All three tests on the hints
are made: the six counts do not fall and stay at most 55, the places rise within each polynomial, and the unused
places are zero. -/
noncomputable def sigOf : Bytes → Option Sig := Shared.GamesMoulin.Strong.sigDecode
end Refine.MoulinMajorityFull
