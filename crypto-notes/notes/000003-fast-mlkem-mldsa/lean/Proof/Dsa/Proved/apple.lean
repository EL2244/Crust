import Proof.Dsa.Backed.apple
import Proof.Dsa.Ran.apple
namespace PQ
theorem dsa_apple : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => Dsa.api K "apple" :=
  ⟨_, Dsa.keys_sized _, Dsa.apple_backed.proved Top.apple_stands Dsa.appleRan.all⟩
end PQ
