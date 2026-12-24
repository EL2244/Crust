import Proof.Left.Ran.neon.Kem512
import Proof.Left.Ran.neon.Kem768
import Proof.Left.Ran.neon.Kem1024
import Proof.Left.Ran.neon.Sign44
import Proof.Left.Ran.neon.Signmu44
import Proof.Left.Ran.neon.Signprepared44
import Proof.Left.Ran.neon.Signpreparedmu44
import Proof.Left.Ran.neon.Keygen44
import Proof.Left.Ran.neon.Verify44
import Proof.Left.Ran.neon.Sign65
import Proof.Left.Ran.neon.Signmu65
import Proof.Left.Ran.neon.Signprepared65
import Proof.Left.Ran.neon.Signpreparedmu65
import Proof.Left.Ran.neon.Keygen65
import Proof.Left.Ran.neon.Verify65
import Proof.Left.Ran.neon.Sign87
import Proof.Left.Ran.neon.Signmu87
import Proof.Left.Ran.neon.Signprepared87
import Proof.Left.Ran.neon.Signpreparedmu87
import Proof.Left.Ran.neon.Keygen87
import Proof.Left.Ran.neon.Verify87
import Proof.Kem.Proved.neon
import Proof.Dsa.Proved.neon
import Proof.Sha3.Proved.neon
namespace PQ.Left.neon
theorem tidy : Build.Tidy ⟨true, Top.neonAsm, Text.neon⟩ "neon" := by
  refine ⟨kem_cleared (Kem.neon_backed (by simp [Top.neonAsm]) (by simp [Top.neonAsm]) (by simp [Top.neonAsm])) (kem_tables _ (by simp)) (kem_shapes _ (by simp)) Top.neon_stands Kem.neonRan.all ?_,
    dsa_cleared Dsa.neon_backed (dsa_tables _ (by simp)) (dsa_shapes _ (by simp)) Top.neon_stands Dsa.neonRan.all ?_,
    sha3_cleared (Sha3.formed _ _ Sha3.neon.checked (fun _ => Sha3.neon.plan.quiet) rfl (by decide) (by simp [Top.neonPool, Sha3.neon.pair])
      (by simp [Top.neonPool, Sha3.neon.pair]) (Top.neonPool_acts (by simp [Top.neonAsm]))) Top.neon_stands (by decide +kernel)
      ⟨absorb, squeeze⟩⟩
  · simp only [Kem.sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨keygen512, encaps512, decaps512, prepare_ek512, prepare_dk512, keygen_prepared512, encaps_prepared512, decaps_prepared512⟩, ⟨keygen768, encaps768, decaps768, prepare_ek768, prepare_dk768, keygen_prepared768, encaps_prepared768, decaps_prepared768⟩, ⟨keygen1024, encaps1024, decaps1024, prepare_ek1024, prepare_dk1024, keygen_prepared1024, encaps_prepared1024, decaps_prepared1024⟩⟩
  · simp only [Dsa.offered, Dsa.sets, Dsa.Fn.all, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨mu, keygen44, sign44, sign_mu44, verify44, verify_mu44, prepare_sk44, keygen_prepared44, sign_prepared44, sign_prepared_mu44, prepare_pk44, verify_prepared44, verify_prepared_mu44, keygen65, sign65, sign_mu65, verify65, verify_mu65, prepare_sk65, keygen_prepared65, sign_prepared65, sign_prepared_mu65, prepare_pk65, verify_prepared65, verify_prepared_mu65, keygen87, sign87, sign_mu87, verify87, verify_mu87, prepare_sk87, keygen_prepared87, sign_prepared87, sign_prepared_mu87, prepare_pk87, verify_prepared87, verify_prepared_mu87⟩
end PQ.Left.neon
