import Witness.Sample.Witness
import Proof.Code.dsa_avx2
import Proof.Code.dsa_avx512y
import Proof.Code.dsa_avx512
import Proof.Code.dsa_sample_neon
import Proof.Code.kem_avx2
import Proof.Code.kem_avx512y
import Proof.Code.kem_avx512
import Proof.Code.kem_neon
/-! # The programs with samplers meet the size condition of the witness -/
namespace PQ.Sample
open PQ.Code

theorem roomy_all : [dsa_avx2, dsa_avx512y, dsa_avx512, dsa_sample_neon, kem_avx2, kem_avx512y, kem_avx512, kem_neon].all roomy = true := by
  decide +kernel

end PQ.Sample
