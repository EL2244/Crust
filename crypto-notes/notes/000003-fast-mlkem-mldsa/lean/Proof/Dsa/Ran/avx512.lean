import Proof.Dsa.Ran.avx512.Sign44
import Proof.Dsa.Ran.avx512.Signmu44
import Proof.Dsa.Ran.avx512.Signprepared44
import Proof.Dsa.Ran.avx512.Signpreparedmu44
import Proof.Dsa.Ran.avx512.Keygen44
import Proof.Dsa.Ran.avx512.Preparesk44
import Proof.Dsa.Ran.avx512.Verify44
import Proof.Dsa.Ran.avx512.Sign65
import Proof.Dsa.Ran.avx512.Signmu65
import Proof.Dsa.Ran.avx512.Signprepared65
import Proof.Dsa.Ran.avx512.Signpreparedmu65
import Proof.Dsa.Ran.avx512.Keygen65
import Proof.Dsa.Ran.avx512.Preparesk65
import Proof.Dsa.Ran.avx512.Verify65
import Proof.Dsa.Ran.avx512.Sign87
import Proof.Dsa.Ran.avx512.Signmu87
import Proof.Dsa.Ran.avx512.Signprepared87
import Proof.Dsa.Ran.avx512.Signpreparedmu87
import Proof.Dsa.Ran.avx512.Keygen87
import Proof.Dsa.Ran.avx512.Preparesk87
import Proof.Dsa.Ran.avx512.Verify87
namespace PQ.Dsa.avx512Ran
theorem all : Blind (Top.linked Text.avx512) (@Build.Routines · avx512) fun _ : Perm => api (keys avx512.T) "avx512" := Build.all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen44.ran, sign44.ran, sign_mu44.ran, verify44.ran, verify_mu44.ran, prepare_sk44.ran, keygen_prepared44.ran, sign_prepared44.ran, sign_prepared_mu44.ran, prepare_pk44.ran, verify_prepared44.ran, verify_prepared_mu44.ran⟩, ⟨keygen65.ran, sign65.ran, sign_mu65.ran, verify65.ran, verify_mu65.ran, prepare_sk65.ran, keygen_prepared65.ran, sign_prepared65.ran, sign_prepared_mu65.ran, prepare_pk65.ran, verify_prepared65.ran, verify_prepared_mu65.ran⟩, ⟨keygen87.ran, sign87.ran, sign_mu87.ran, verify87.ran, verify_mu87.ran, prepare_sk87.ran, keygen_prepared87.ran, sign_prepared87.ran, sign_prepared_mu87.ran, prepare_pk87.ran, verify_prepared87.ran, verify_prepared_mu87.ran⟩⟩)
end PQ.Dsa.avx512Ran
