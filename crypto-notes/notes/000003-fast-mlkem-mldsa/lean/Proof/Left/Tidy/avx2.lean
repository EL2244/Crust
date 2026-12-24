import Proof.Left.Ran.avx2.Kem512
import Proof.Left.Ran.avx2.Kem768
import Proof.Left.Ran.avx2.Kem1024
import Proof.Left.Ran.avx2.Sign44
import Proof.Left.Ran.avx2.Signmu44
import Proof.Left.Ran.avx2.Signprepared44
import Proof.Left.Ran.avx2.Signpreparedmu44
import Proof.Left.Ran.avx2.Keygen44
import Proof.Left.Ran.avx2.Verify44
import Proof.Left.Ran.avx2.Sign65
import Proof.Left.Ran.avx2.Signmu65
import Proof.Left.Ran.avx2.Signprepared65
import Proof.Left.Ran.avx2.Signpreparedmu65
import Proof.Left.Ran.avx2.Keygen65
import Proof.Left.Ran.avx2.Verify65
import Proof.Left.Ran.avx2.Sign87
import Proof.Left.Ran.avx2.Signmu87
import Proof.Left.Ran.avx2.Signprepared87
import Proof.Left.Ran.avx2.Signpreparedmu87
import Proof.Left.Ran.avx2.Keygen87
import Proof.Left.Ran.avx2.Verify87
import Proof.Kem.Proved.avx2
import Proof.Dsa.Proved.avx2
import Proof.Sha3.Proved.avx2
namespace PQ.Left.avx2
theorem tidy : Build.Tidy ⟨false, Top.avx2Asm, Text.avx2⟩ "avx2" := by
  refine ⟨kem_cleared (Kem.avx2_backed (by simp [Top.avx2Asm]) (by simp [Top.avx2Asm]) (by simp [Top.avx2Asm])) (kem_tables _ (by simp)) (kem_shapes _ (by simp)) Top.avx2_stands Kem.avx2Ran.all ?_,
    dsa_cleared Dsa.avx2_backed (dsa_tables _ (by simp)) (dsa_shapes _ (by simp)) Top.avx2_stands Dsa.avx2Ran.all ?_,
    sha3_cleared (Sha3.formed _ _ Sha3.avx2.checked (fun _ => Sha3.avx2.plan.quiet) rfl (by decide) (by simp [Top.avx2Pool, Sha3.avx2.pair])
      (by simp [Top.avx2Pool, Sha3.avx2.pair]) (Top.avx2Pool_acts (by simp [Top.avx2Asm]))) Top.avx2_stands (by decide +kernel)
      ⟨absorb, squeeze⟩⟩
  · simp only [Kem.sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨keygen512, encaps512, decaps512, prepare_ek512, prepare_dk512, keygen_prepared512, encaps_prepared512, decaps_prepared512⟩, ⟨keygen768, encaps768, decaps768, prepare_ek768, prepare_dk768, keygen_prepared768, encaps_prepared768, decaps_prepared768⟩, ⟨keygen1024, encaps1024, decaps1024, prepare_ek1024, prepare_dk1024, keygen_prepared1024, encaps_prepared1024, decaps_prepared1024⟩⟩
  · simp only [Dsa.offered, Dsa.sets, Dsa.Fn.all, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨mu, keygen44, sign44, sign_mu44, verify44, verify_mu44, prepare_sk44, keygen_prepared44, sign_prepared44, sign_prepared_mu44, prepare_pk44, verify_prepared44, verify_prepared_mu44, keygen65, sign65, sign_mu65, verify65, verify_mu65, prepare_sk65, keygen_prepared65, sign_prepared65, sign_prepared_mu65, prepare_pk65, verify_prepared65, verify_prepared_mu65, keygen87, sign87, sign_mu87, verify87, verify_mu87, prepare_sk87, keygen_prepared87, sign_prepared87, sign_prepared_mu87, prepare_pk87, verify_prepared87, verify_prepared_mu87⟩
end PQ.Left.avx2
