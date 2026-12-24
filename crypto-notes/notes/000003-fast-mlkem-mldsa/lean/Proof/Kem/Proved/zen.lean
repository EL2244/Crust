import Proof.Kem.Backed.zen
import Proof.Kem.Ran.zen
import Proof.Top.Stands.zen
namespace PQ
theorem kem_zen : ∃ K, Build.Proved ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => Kem.api K "zen" :=
  have b : Kem.zenBuild.Backed Top.zenAsm := Kem.zen_backed (by simp [Top.zenAsm]) (by simp [Top.zenAsm]) (by simp [Top.zenAsm]) (by simp [Top.zenAsm])
  ⟨_, b.proved Top.zen_stands Kem.zenRan.all⟩
end PQ
