import Proof.Dsa.Backed.avx512y
import Proof.Dsa.Ran.avx512y
namespace PQ
theorem dsa_avx512y : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => Dsa.api K "avx512y" :=
  ⟨_, Dsa.keys_sized _, Dsa.avx512y_backed.proved Top.avx512y_stands Dsa.avx512yRan.all⟩
end PQ
