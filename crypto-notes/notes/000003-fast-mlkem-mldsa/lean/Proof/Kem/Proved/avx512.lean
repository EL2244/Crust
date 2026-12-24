import Proof.Kem.Backed.avx512
import Proof.Kem.Ran.avx512
import Proof.Top.Stands.avx512
namespace PQ
theorem kem_avx512 : ∃ K, Build.Proved ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => Kem.api K "avx512" :=
  have b : Kem.avx512Build.Backed Top.avx512Asm := Kem.avx512_backed (by simp [Top.avx512Asm]) (by simp [Top.avx512Asm]) (by simp [Top.avx512Asm])
  ⟨_, b.proved Top.avx512_stands Kem.avx512Ran.all⟩
end PQ
