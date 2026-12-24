import Proof.Kem.Backed.avx512y
import Proof.Kem.Ran.avx512y
import Proof.Top.Stands.avx512y
namespace PQ
theorem kem_avx512y : ∃ K, Build.Proved ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => Kem.api K "avx512y" :=
  have b : Kem.avx512yBuild.Backed Top.avx512yAsm := Kem.avx512y_backed (by simp [Top.avx512yAsm]) (by simp [Top.avx512yAsm]) (by simp [Top.avx512yAsm])
  ⟨_, b.proved Top.avx512y_stands Kem.avx512yRan.all⟩
end PQ
