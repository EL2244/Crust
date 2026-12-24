import Proof.Kem.Backed.avx2
import Proof.Kem.Ran.avx2
import Proof.Top.Stands.avx2
namespace PQ
theorem kem_avx2 : ∃ K, Build.Proved ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => Kem.api K "avx2" :=
  have b : Kem.avx2Build.Backed Top.avx2Asm := Kem.avx2_backed (by simp [Top.avx2Asm]) (by simp [Top.avx2Asm]) (by simp [Top.avx2Asm])
  ⟨_, b.proved Top.avx2_stands Kem.avx2Ran.all⟩
end PQ
