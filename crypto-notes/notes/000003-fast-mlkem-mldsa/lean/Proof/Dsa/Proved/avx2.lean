import Proof.Dsa.Backed.avx2
import Proof.Dsa.Ran.avx2
namespace PQ
theorem dsa_avx2 : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => Dsa.api K "avx2" :=
  ⟨_, Dsa.keys_sized _, Dsa.avx2_backed.proved Top.avx2_stands Dsa.avx2Ran.all⟩
end PQ
