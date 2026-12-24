import Proof.Kem.Backed.neon
import Proof.Kem.Ran.neon
import Proof.Top.Stands.neon
namespace PQ
theorem kem_neon : ∃ K, Build.Proved ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => Kem.api K "neon" :=
  have b : Kem.neonBuild.Backed Top.neonAsm := Kem.neon_backed (by simp [Top.neonAsm]) (by simp [Top.neonAsm]) (by simp [Top.neonAsm])
  ⟨_, b.proved Top.neon_stands Kem.neonRan.all⟩
end PQ
