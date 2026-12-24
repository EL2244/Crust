import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function noise_prepare3 Port.kemText "fastpq_kem_noise_prepare3_portable" (jobs T 0 [noisePrepare 3]).sig
end PQ.Kem.Portable
