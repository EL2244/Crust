import Proof.Dsa.Backed.neon
import Proof.Dsa.Ran.neon
namespace PQ
theorem dsa_neon : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => Dsa.api K "neon" :=
  ⟨_, Dsa.keys_sized _, Dsa.neon_backed.proved Top.neon_stands Dsa.neonRan.all⟩
end PQ
