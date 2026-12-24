import Proof.Dsa.Backed.sha3
import Proof.Dsa.Ran.sha3
namespace PQ
theorem dsa_sha3 : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => Dsa.api K "sha3" :=
  ⟨_, Dsa.keys_sized _, Dsa.sha3_backed.proved Top.sha3_stands Dsa.sha3Ran.all⟩
end PQ
