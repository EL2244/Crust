import Proof.Kem.Ran.avx512y.P512a
import Proof.Kem.Ran.avx512y.P512b
import Proof.Kem.Ran.avx512y.P768a
import Proof.Kem.Ran.avx512y.P768b
import Proof.Kem.Ran.avx512y.P1024a
import Proof.Kem.Ran.avx512y.P1024b
namespace PQ.Kem.avx512yRan
theorem all : Blind (Top.linked Text.avx512y) (fun π => @Build.Routines π avx512yBuild) fun _ : Perm => api (keys avx512yBuild.L) "avx512y" := Build.all (by
  simp only [sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨keygen512.ran, encaps512.ran, decaps512.ran, prepare_ek512.ran, prepare_dk512.ran, keygen_prepared512.ran, encaps_prepared512.ran, decaps_prepared512.ran⟩, ⟨keygen768.ran, encaps768.ran, decaps768.ran, prepare_ek768.ran, prepare_dk768.ran, keygen_prepared768.ran, encaps_prepared768.ran, decaps_prepared768.ran⟩, ⟨keygen1024.ran, encaps1024.ran, decaps1024.ran, prepare_ek1024.ran, prepare_dk1024.ran, keygen_prepared1024.ran, encaps_prepared1024.ran, decaps_prepared1024.ran⟩⟩)
end PQ.Kem.avx512yRan
