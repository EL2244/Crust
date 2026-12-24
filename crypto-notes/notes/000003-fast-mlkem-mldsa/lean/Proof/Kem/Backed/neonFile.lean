import Proof.Kem.Backs
import Proof.Kem.Run.neon
import Proof.Sample.Acts
import Proof.Sample.Code.KemNeonSample
namespace PQ.Kem
open PQ.Code
theorem neon_listed {asm : List Isa.Core.Program} (h : kem_neon ∈ asm) : Listed asm Kem.neon neonKem :=
  Acting.listed (((Acting.map fun _ k => Sample.kem_sample_neon.samples.kem_acts (by revert k; simp; omega)).append (.arithmetic neon_jobs neon_selects)).append (.map fun x k => (neon_riding x k).acts)) (by decide +kernel) h
end PQ.Kem
