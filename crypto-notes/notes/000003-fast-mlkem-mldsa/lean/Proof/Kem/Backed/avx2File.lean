import Proof.Kem.Backs
import Proof.Kem.Run.avx2
import Proof.Sample.Acts
import Proof.Sample.Code.KemAvx2Sample
namespace PQ.Kem
open PQ.Code
theorem avx2_listed {asm : List Isa.Core.Program} (h : kem_avx2 ∈ asm) : Listed asm Kem.avx2 avx2Kem :=
  Acting.listed ((Acting.map fun _ k => Sample.kem_sample_avx2.samples.kem_acts (by revert k; simp; omega)).append (.arithmetic avx2_jobs avx2_selects)) (by decide +kernel) h
end PQ.Kem
