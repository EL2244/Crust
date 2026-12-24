import Proof.Dsa.Backed.v2
import Proof.Dsa.Ran.v2
namespace PQ
theorem dsa_v2 : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => Dsa.api K "v2" :=
  ⟨_, Dsa.keys_sized _, Dsa.v2_backed.proved Top.v2_stands Dsa.v2Ran.all⟩
end PQ
