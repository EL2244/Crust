import Proof.Left.Ran.sha3.Kem512
import Proof.Left.Ran.sha3.Kem768
import Proof.Left.Ran.sha3.Kem1024
import Proof.Left.Ran.sha3.Sign44
import Proof.Left.Ran.sha3.Signmu44
import Proof.Left.Ran.sha3.Signprepared44
import Proof.Left.Ran.sha3.Signpreparedmu44
import Proof.Left.Ran.sha3.Keygen44
import Proof.Left.Ran.sha3.Verify44
import Proof.Left.Ran.sha3.Sign65
import Proof.Left.Ran.sha3.Signmu65
import Proof.Left.Ran.sha3.Signprepared65
import Proof.Left.Ran.sha3.Signpreparedmu65
import Proof.Left.Ran.sha3.Keygen65
import Proof.Left.Ran.sha3.Verify65
import Proof.Left.Ran.sha3.Sign87
import Proof.Left.Ran.sha3.Signmu87
import Proof.Left.Ran.sha3.Signprepared87
import Proof.Left.Ran.sha3.Signpreparedmu87
import Proof.Left.Ran.sha3.Keygen87
import Proof.Left.Ran.sha3.Verify87
import Proof.Kem.Proved.sha3
import Proof.Dsa.Proved.sha3
import Proof.Sha3.Proved.sha3
namespace PQ.Left.sha3
theorem tidy : Build.Tidy ⟨true, Top.sha3Asm, Text.sha3⟩ "sha3" := by
  refine ⟨kem_cleared (Kem.sha3_backed (by simp [Top.sha3Asm]) (by simp [Top.sha3Asm]) (by simp [Top.sha3Asm])) (kem_tables _ (by simp)) (kem_shapes _ (by simp)) Top.sha3_stands Kem.sha3Ran.all ?_,
    dsa_cleared Dsa.sha3_backed (dsa_tables _ (by simp)) (dsa_shapes _ (by simp)) Top.sha3_stands Dsa.sha3Ran.all ?_,
    sha3_cleared (Sha3.formed _ _ Sha3.sha3.checked (fun _ => Sha3.sha3.plan.quiet) rfl (by decide) (by simp [Top.sha3Pool, Sha3.sha3.pair])
      (by simp [Top.sha3Pool, Sha3.sha3.pair]) (Top.sha3Pool_acts (by simp [Top.sha3Asm]))) Top.sha3_stands (by decide +kernel)
      ⟨absorb, squeeze⟩⟩
  · simp only [Kem.sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨keygen512, encaps512, decaps512, prepare_ek512, prepare_dk512, keygen_prepared512, encaps_prepared512, decaps_prepared512⟩, ⟨keygen768, encaps768, decaps768, prepare_ek768, prepare_dk768, keygen_prepared768, encaps_prepared768, decaps_prepared768⟩, ⟨keygen1024, encaps1024, decaps1024, prepare_ek1024, prepare_dk1024, keygen_prepared1024, encaps_prepared1024, decaps_prepared1024⟩⟩
  · simp only [Dsa.offered, Dsa.sets, Dsa.Fn.all, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨mu, keygen44, sign44, sign_mu44, verify44, verify_mu44, prepare_sk44, keygen_prepared44, sign_prepared44, sign_prepared_mu44, prepare_pk44, verify_prepared44, verify_prepared_mu44, keygen65, sign65, sign_mu65, verify65, verify_mu65, prepare_sk65, keygen_prepared65, sign_prepared65, sign_prepared_mu65, prepare_pk65, verify_prepared65, verify_prepared_mu65, keygen87, sign87, sign_mu87, verify87, verify_mu87, prepare_sk87, keygen_prepared87, sign_prepared87, sign_prepared_mu87, prepare_pk87, verify_prepared87, verify_prepared_mu87⟩
end PQ.Left.sha3
