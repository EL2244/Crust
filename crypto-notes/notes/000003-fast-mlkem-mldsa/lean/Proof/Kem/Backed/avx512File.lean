import Proof.Kem.Backs
import Proof.Kem.Run.avx512
import Proof.Sample.Acts
import Proof.Sample.Code.KemAvx512Sample
namespace PQ.Kem
open PQ.Code
theorem avx512_listed {asm : List Isa.Core.Program} (h : kem_avx512 ∈ asm) : Listed asm Kem.avx512 avx512Kem :=
  Acting.listed ((Acting.map fun _ k => Sample.kem_sample_avx512.samples.kem_acts (by revert k; simp; omega)).append (.arithmetic avx512_jobs avx512_selects)) (by decide +kernel) h
end PQ.Kem
