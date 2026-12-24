import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function noise_ntt2 Port.kemText "fastpq_kem_noise_ntt2_portable" (jobs T 0 [noiseNtt 2]).sig
end PQ.Kem.Portable
