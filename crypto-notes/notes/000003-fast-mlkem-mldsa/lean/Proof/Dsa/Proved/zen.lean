import Proof.Dsa.Backed.zen
import Proof.Dsa.Ran.zen
namespace PQ
theorem dsa_zen : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => Dsa.api K "zen" :=
  ⟨_, Dsa.keys_sized _, Dsa.zen_backed.proved Top.zen_stands Dsa.zenRan.all⟩
end PQ
