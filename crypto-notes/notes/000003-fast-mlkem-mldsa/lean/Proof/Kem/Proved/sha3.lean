import Proof.Kem.Backed.sha3
import Proof.Kem.Ran.sha3
import Proof.Top.Stands.sha3
namespace PQ
theorem kem_sha3 : ∃ K, Build.Proved ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => Kem.api K "sha3" :=
  have b : Kem.sha3Build.Backed Top.sha3Asm := Kem.sha3_backed (by simp [Top.sha3Asm]) (by simp [Top.sha3Asm]) (by simp [Top.sha3Asm])
  ⟨_, b.proved Top.sha3_stands Kem.sha3Ran.all⟩
end PQ
