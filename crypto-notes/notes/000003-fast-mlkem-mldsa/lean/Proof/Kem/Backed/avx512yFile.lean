import Proof.Kem.Backs
import Proof.Kem.Run.avx512y
import Proof.Sample.Acts
import Proof.Sample.Code.KemAvx512ySample
namespace PQ.Kem
open PQ.Code
theorem avx512y_listed {asm : List Isa.Core.Program} (h : kem_avx512y ∈ asm) : Listed asm Kem.avx512y avx512yKem :=
  Acting.listed ((Acting.map fun _ k => Sample.kem_sample_avx512y.samples.kem_acts (by revert k; simp; omega)).append (.arithmetic avx512y_jobs avx512y_selects)) (by decide +kernel) h
end PQ.Kem
