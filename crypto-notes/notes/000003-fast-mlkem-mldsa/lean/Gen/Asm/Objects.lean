import Gen.Asm.Files
import Gen.Image.dsa_avx2
import Gen.Image.dsa_avx512
import Gen.Image.dsa_avx512y
import Gen.Image.edge_avx512
import Gen.Image.edge_x86
import Gen.Image.keccak_avx2
import Gen.Image.keccak_avx512
import Gen.Image.keccak_avx512y
import Gen.Image.keccak_zen
import Gen.Image.kem_avx2
import Gen.Image.kem_avx512
import Gen.Image.kem_avx512y
import Gen.Image.dsa_neon
import Gen.Image.dsa_sample_neon
import Gen.Image.dsa_wide
import Gen.Image.dsa_windows
import Gen.Image.edge_a64
import Gen.Image.keccak_apple
import Gen.Image.keccak_neon
import Gen.Image.keccak_sha3
import Gen.Image.keccak_v2
import Gen.Image.kem_neon
namespace PQ.Top
open PQ.Code
def objects : List (Isa.Core.Program × Isa.Link.Object) := [
  (dsa_avx2, Image.dsa_avx2.object dsa_avx2),
  (dsa_avx512, Image.dsa_avx512.object dsa_avx512),
  (dsa_avx512y, Image.dsa_avx512y.object dsa_avx512y),
  (edge_avx512, Image.edge_avx512.object edge_avx512),
  (edge_x86, Image.edge_x86.object edge_x86),
  (keccak_avx2, Image.keccak_avx2.object keccak_avx2),
  (keccak_avx512, Image.keccak_avx512.object keccak_avx512),
  (keccak_avx512y, Image.keccak_avx512y.object keccak_avx512y),
  (keccak_zen, Image.keccak_zen.object keccak_zen),
  (kem_avx2, Image.kem_avx2.object kem_avx2),
  (kem_avx512, Image.kem_avx512.object kem_avx512),
  (kem_avx512y, Image.kem_avx512y.object kem_avx512y),
  (dsa_neon, Image.dsa_neon.object dsa_neon),
  (dsa_sample_neon, Image.dsa_sample_neon.object dsa_sample_neon),
  (dsa_wide, Image.dsa_wide.object dsa_wide),
  (dsa_windows, Image.dsa_windows.object dsa_windows),
  (edge_a64, Image.edge_a64.object edge_a64),
  (keccak_apple, Image.keccak_apple.object keccak_apple),
  (keccak_neon, Image.keccak_neon.object keccak_neon),
  (keccak_sha3, Image.keccak_sha3.object keccak_sha3),
  (keccak_v2, Image.keccak_v2.object keccak_v2),
  (kem_neon, Image.kem_neon.object kem_neon)]
end PQ.Top
