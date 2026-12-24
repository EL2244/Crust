import Proof.Dsa.Backed.avx512
import Proof.Dsa.Ran.avx512
namespace PQ
theorem dsa_avx512 : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => Dsa.api K "avx512" :=
  ⟨_, Dsa.keys_sized _, Dsa.avx512_backed.proved Top.avx512_stands Dsa.avx512Ran.all⟩
end PQ
