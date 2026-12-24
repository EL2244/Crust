import Proof.Dsa.Ran.sha3.Sign44
import Proof.Dsa.Ran.sha3.Signmu44
import Proof.Dsa.Ran.sha3.Signprepared44
import Proof.Dsa.Ran.sha3.Signpreparedmu44
import Proof.Dsa.Ran.sha3.Keygen44
import Proof.Dsa.Ran.sha3.Preparesk44
import Proof.Dsa.Ran.sha3.Verify44
import Proof.Dsa.Ran.sha3.Sign65
import Proof.Dsa.Ran.sha3.Signmu65
import Proof.Dsa.Ran.sha3.Signprepared65
import Proof.Dsa.Ran.sha3.Signpreparedmu65
import Proof.Dsa.Ran.sha3.Keygen65
import Proof.Dsa.Ran.sha3.Preparesk65
import Proof.Dsa.Ran.sha3.Verify65
import Proof.Dsa.Ran.sha3.Sign87
import Proof.Dsa.Ran.sha3.Signmu87
import Proof.Dsa.Ran.sha3.Signprepared87
import Proof.Dsa.Ran.sha3.Signpreparedmu87
import Proof.Dsa.Ran.sha3.Keygen87
import Proof.Dsa.Ran.sha3.Preparesk87
import Proof.Dsa.Ran.sha3.Verify87
namespace PQ.Dsa.sha3Ran
theorem all : Blind (Top.linked Text.sha3) (@Build.Routines · sha3) fun _ : Perm => api (keys sha3.T) "sha3" := Build.all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen44.ran, sign44.ran, sign_mu44.ran, verify44.ran, verify_mu44.ran, prepare_sk44.ran, keygen_prepared44.ran, sign_prepared44.ran, sign_prepared_mu44.ran, prepare_pk44.ran, verify_prepared44.ran, verify_prepared_mu44.ran⟩, ⟨keygen65.ran, sign65.ran, sign_mu65.ran, verify65.ran, verify_mu65.ran, prepare_sk65.ran, keygen_prepared65.ran, sign_prepared65.ran, sign_prepared_mu65.ran, prepare_pk65.ran, verify_prepared65.ran, verify_prepared_mu65.ran⟩, ⟨keygen87.ran, sign87.ran, sign_mu87.ran, verify87.ran, verify_mu87.ran, prepare_sk87.ran, keygen_prepared87.ran, sign_prepared87.ran, sign_prepared_mu87.ran, prepare_pk87.ran, verify_prepared87.ran, verify_prepared_mu87.ran⟩⟩)
end PQ.Dsa.sha3Ran
