import Proof.Port.Run.Dsa.Top_sign44
import Proof.Port.Run.Dsa.Top_sign_mu44
import Proof.Port.Run.Dsa.Top_sign_prepared44
import Proof.Port.Run.Dsa.Top_sign_prepared_mu44
import Proof.Port.Run.Dsa.Top_keygen44
import Proof.Port.Run.Dsa.Top_prepare_sk44
import Proof.Port.Run.Dsa.Top_verify44
import Proof.Port.Run.Dsa.Top_sign65
import Proof.Port.Run.Dsa.Top_sign_mu65
import Proof.Port.Run.Dsa.Top_sign_prepared65
import Proof.Port.Run.Dsa.Top_sign_prepared_mu65
import Proof.Port.Run.Dsa.Top_keygen65
import Proof.Port.Run.Dsa.Top_prepare_sk65
import Proof.Port.Run.Dsa.Top_verify65
import Proof.Port.Run.Dsa.Top_sign87
import Proof.Port.Run.Dsa.Top_sign_mu87
import Proof.Port.Run.Dsa.Top_sign_prepared87
import Proof.Port.Run.Dsa.Top_sign_prepared_mu87
import Proof.Port.Run.Dsa.Top_keygen87
import Proof.Port.Run.Dsa.Top_prepare_sk87
import Proof.Port.Run.Dsa.Top_verify87
namespace PQ.Dsa.Portable
theorem top : All := all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen44.ran, sign44.ran, sign_mu44.ran, verify44.ran, verify_mu44.ran, prepare_sk44.ran, keygen_prepared44.ran, sign_prepared44.ran, sign_prepared_mu44.ran, prepare_pk44.ran, verify_prepared44.ran, verify_prepared_mu44.ran⟩, ⟨keygen65.ran, sign65.ran, sign_mu65.ran, verify65.ran, verify_mu65.ran, prepare_sk65.ran, keygen_prepared65.ran, sign_prepared65.ran, sign_prepared_mu65.ran, prepare_pk65.ran, verify_prepared65.ran, verify_prepared_mu65.ran⟩, ⟨keygen87.ran, sign87.ran, sign_mu87.ran, verify87.ran, verify_mu87.ran, prepare_sk87.ran, keygen_prepared87.ran, sign_prepared87.ran, sign_prepared_mu87.ran, prepare_pk87.ran, verify_prepared87.ran, verify_prepared_mu87.ran⟩⟩)
end PQ.Dsa.Portable
