import Proof.Left.Ran.zen.Kem512
import Proof.Left.Ran.zen.Kem768
import Proof.Left.Ran.zen.Kem1024
import Proof.Left.Ran.zen.Sign44
import Proof.Left.Ran.zen.Signmu44
import Proof.Left.Ran.zen.Signprepared44
import Proof.Left.Ran.zen.Signpreparedmu44
import Proof.Left.Ran.zen.Keygen44
import Proof.Left.Ran.zen.Verify44
import Proof.Left.Ran.zen.Sign65
import Proof.Left.Ran.zen.Signmu65
import Proof.Left.Ran.zen.Signprepared65
import Proof.Left.Ran.zen.Signpreparedmu65
import Proof.Left.Ran.zen.Keygen65
import Proof.Left.Ran.zen.Verify65
import Proof.Left.Ran.zen.Sign87
import Proof.Left.Ran.zen.Signmu87
import Proof.Left.Ran.zen.Signprepared87
import Proof.Left.Ran.zen.Signpreparedmu87
import Proof.Left.Ran.zen.Keygen87
import Proof.Left.Ran.zen.Verify87
import Proof.Kem.Proved.zen
import Proof.Dsa.Proved.zen
import Proof.Sha3.Proved.zen
namespace PQ.Left.zen
theorem tidy : Build.Tidy ⟨false, Top.zenAsm, Text.zen⟩ "zen" := by
  refine ⟨kem_cleared (Kem.zen_backed (by simp [Top.zenAsm]) (by simp [Top.zenAsm]) (by simp [Top.zenAsm]) (by simp [Top.zenAsm])) (kem_tables _ (by simp)) (kem_shapes _ (by simp)) Top.zen_stands Kem.zenRan.all ?_,
    dsa_cleared Dsa.zen_backed (dsa_tables _ (by simp)) (dsa_shapes _ (by simp)) Top.zen_stands Dsa.zenRan.all ?_,
    sha3_cleared (Sha3.formed _ _ Sha3.zen.checked (fun _ => Sha3.zen.plan.quiet) rfl (by decide) (by simp [Top.zenPool, Sha3.zen.pair])
      (by simp [Top.zenPool, Sha3.zen.pair]) (Top.zenPool_acts (by simp [Top.zenAsm]) (by simp [Top.zenAsm]))) Top.zen_stands (by decide +kernel)
      ⟨absorb, squeeze⟩⟩
  · simp only [Kem.sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨keygen512, encaps512, decaps512, prepare_ek512, prepare_dk512, keygen_prepared512, encaps_prepared512, decaps_prepared512⟩, ⟨keygen768, encaps768, decaps768, prepare_ek768, prepare_dk768, keygen_prepared768, encaps_prepared768, decaps_prepared768⟩, ⟨keygen1024, encaps1024, decaps1024, prepare_ek1024, prepare_dk1024, keygen_prepared1024, encaps_prepared1024, decaps_prepared1024⟩⟩
  · simp only [Dsa.offered, Dsa.sets, Dsa.Fn.all, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨mu, keygen44, sign44, sign_mu44, verify44, verify_mu44, prepare_sk44, keygen_prepared44, sign_prepared44, sign_prepared_mu44, prepare_pk44, verify_prepared44, verify_prepared_mu44, keygen65, sign65, sign_mu65, verify65, verify_mu65, prepare_sk65, keygen_prepared65, sign_prepared65, sign_prepared_mu65, prepare_pk65, verify_prepared65, verify_prepared_mu65, keygen87, sign87, sign_mu87, verify87, verify_mu87, prepare_sk87, keygen_prepared87, sign_prepared87, sign_prepared_mu87, prepare_pk87, verify_prepared87, verify_prepared_mu87⟩
end PQ.Left.zen
