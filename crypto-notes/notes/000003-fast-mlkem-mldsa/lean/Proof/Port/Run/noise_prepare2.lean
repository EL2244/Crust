import Proof.Port.Text
import Proof.Port.KemJobs
namespace PQ.Kem.Portable
c_function noise_prepare2 Port.kemText "fastpq_kem_noise_prepare2_portable" (jobs T 0 [noisePrepare 2]).sig
end PQ.Kem.Portable
