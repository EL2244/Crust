import Proof.Dsa.Backed.challenges_avx2_8.Real
import Proof.Sample.Acts
import Proof.Sample.Ball.Avx2
namespace PQ.Dsa
theorem challenges_avx2_8 {asm} : Code.dsa_avx2 ∈ asm → Listed asm (x86 8).target 64 (challenges "avx2") :=
  .of (challenges_avx2_8.eq ▸ List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx2.acts _ rfl (by decide) (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 challenges_avx2_8.real)
end PQ.Dsa
