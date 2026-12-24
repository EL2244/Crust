import Proof.Kem.Backed.apple
import Proof.Kem.Ran.apple
import Proof.Top.Stands.apple
namespace PQ
theorem kem_apple : ∃ K, Build.Proved ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => Kem.api K "apple" :=
  have b : Kem.appleBuild.Backed Top.appleAsm := Kem.apple_backed (by simp [Top.appleAsm]) (by simp [Top.appleAsm]) (by simp [Top.appleAsm])
  ⟨_, b.proved Top.apple_stands Kem.appleRan.all⟩
end PQ
