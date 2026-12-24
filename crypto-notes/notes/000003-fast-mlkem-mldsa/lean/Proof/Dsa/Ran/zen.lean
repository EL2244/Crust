import Proof.Dsa.Ran.zen.Sign44
import Proof.Dsa.Ran.zen.Signmu44
import Proof.Dsa.Ran.zen.Signprepared44
import Proof.Dsa.Ran.zen.Signpreparedmu44
import Proof.Dsa.Ran.zen.Keygen44
import Proof.Dsa.Ran.zen.Preparesk44
import Proof.Dsa.Ran.zen.Verify44
import Proof.Dsa.Ran.zen.Sign65
import Proof.Dsa.Ran.zen.Signmu65
import Proof.Dsa.Ran.zen.Signprepared65
import Proof.Dsa.Ran.zen.Signpreparedmu65
import Proof.Dsa.Ran.zen.Keygen65
import Proof.Dsa.Ran.zen.Preparesk65
import Proof.Dsa.Ran.zen.Verify65
import Proof.Dsa.Ran.zen.Sign87
import Proof.Dsa.Ran.zen.Signmu87
import Proof.Dsa.Ran.zen.Signprepared87
import Proof.Dsa.Ran.zen.Signpreparedmu87
import Proof.Dsa.Ran.zen.Keygen87
import Proof.Dsa.Ran.zen.Preparesk87
import Proof.Dsa.Ran.zen.Verify87
namespace PQ.Dsa.zenRan
theorem all : Blind (Top.linked Text.zen) (@Build.Routines · zen) fun _ : Perm => api (keys zen.T) "zen" := Build.all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen44.ran, sign44.ran, sign_mu44.ran, verify44.ran, verify_mu44.ran, prepare_sk44.ran, keygen_prepared44.ran, sign_prepared44.ran, sign_prepared_mu44.ran, prepare_pk44.ran, verify_prepared44.ran, verify_prepared_mu44.ran⟩, ⟨keygen65.ran, sign65.ran, sign_mu65.ran, verify65.ran, verify_mu65.ran, prepare_sk65.ran, keygen_prepared65.ran, sign_prepared65.ran, sign_prepared_mu65.ran, prepare_pk65.ran, verify_prepared65.ran, verify_prepared_mu65.ran⟩, ⟨keygen87.ran, sign87.ran, sign_mu87.ran, verify87.ran, verify_mu87.ran, prepare_sk87.ran, keygen_prepared87.ran, sign_prepared87.ran, sign_prepared_mu87.ran, prepare_pk87.ran, verify_prepared87.ran, verify_prepared_mu87.ran⟩⟩)
end PQ.Dsa.zenRan
