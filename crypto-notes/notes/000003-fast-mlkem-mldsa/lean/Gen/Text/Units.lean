import NistP.Edge.Include
import TCB.Link
import Gen.Text.portable
/-! # The files of the portable target -/
open NistP.Edge
namespace PQ.Dsa.Portable
c_program dsaText "narrow:domain" "dsa_portable.c"
end PQ.Dsa.Portable
namespace PQ.Port
c_program keccakText "narrow:domain" "keccak_portable.c"
c_program kemText "narrow:domain" "kem_portable.c"
c_program sampleText "narrow:domain" "dsa_sample_portable.c"
c_program wipeText "narrow:domain" "wipe_portable.c"
def library : Program :=
  link Text.portable [("keccak", keccakText), ("kem", kemText), ("dsa", Dsa.Portable.dsaText), ("sample", sampleText), ("wipe", wipeText)]
end PQ.Port
