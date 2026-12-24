import Proof.Dsa.Ran.neon.Sign44
import Proof.Dsa.Ran.neon.Signmu44
import Proof.Dsa.Ran.neon.Signprepared44
import Proof.Dsa.Ran.neon.Signpreparedmu44
import Proof.Dsa.Ran.neon.Keygen44
import Proof.Dsa.Ran.neon.Preparesk44
import Proof.Dsa.Ran.neon.Verify44
import Proof.Dsa.Ran.neon.Sign65
import Proof.Dsa.Ran.neon.Signmu65
import Proof.Dsa.Ran.neon.Signprepared65
import Proof.Dsa.Ran.neon.Signpreparedmu65
import Proof.Dsa.Ran.neon.Keygen65
import Proof.Dsa.Ran.neon.Preparesk65
import Proof.Dsa.Ran.neon.Verify65
import Proof.Dsa.Ran.neon.Sign87
import Proof.Dsa.Ran.neon.Signmu87
import Proof.Dsa.Ran.neon.Signprepared87
import Proof.Dsa.Ran.neon.Signpreparedmu87
import Proof.Dsa.Ran.neon.Keygen87
import Proof.Dsa.Ran.neon.Preparesk87
import Proof.Dsa.Ran.neon.Verify87
namespace PQ.Dsa.neonRan
theorem all : Blind (Top.linked Text.neon) (@Build.Routines · neonB) fun _ : Perm => api (keys neonB.T) "neon" := Build.all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen44.ran, sign44.ran, sign_mu44.ran, verify44.ran, verify_mu44.ran, prepare_sk44.ran, keygen_prepared44.ran, sign_prepared44.ran, sign_prepared_mu44.ran, prepare_pk44.ran, verify_prepared44.ran, verify_prepared_mu44.ran⟩, ⟨keygen65.ran, sign65.ran, sign_mu65.ran, verify65.ran, verify_mu65.ran, prepare_sk65.ran, keygen_prepared65.ran, sign_prepared65.ran, sign_prepared_mu65.ran, prepare_pk65.ran, verify_prepared65.ran, verify_prepared_mu65.ran⟩, ⟨keygen87.ran, sign87.ran, sign_mu87.ran, verify87.ran, verify_mu87.ran, prepare_sk87.ran, keygen_prepared87.ran, sign_prepared87.ran, sign_prepared_mu87.ran, prepare_pk87.ran, verify_prepared87.ran, verify_prepared_mu87.ran⟩⟩)
end PQ.Dsa.neonRan
