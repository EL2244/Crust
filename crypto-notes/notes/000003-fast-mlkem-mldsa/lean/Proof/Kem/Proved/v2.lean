import Proof.Kem.Backed.v2
import Proof.Kem.Ran.v2
import Proof.Top.Stands.v2
namespace PQ
theorem kem_v2 : ∃ K, Build.Proved ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => Kem.api K "v2" :=
  have b : Kem.v2Build.Backed Top.v2Asm := Kem.v2_backed (by simp [Top.v2Asm]) (by simp [Top.v2Asm]) (by simp [Top.v2Asm])
  ⟨_, b.proved Top.v2_stands Kem.v2Ran.all⟩
end PQ
