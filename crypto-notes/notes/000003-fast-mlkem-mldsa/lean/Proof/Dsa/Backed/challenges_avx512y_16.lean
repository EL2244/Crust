import Proof.Dsa.Backed.challenges_avx512y_16.Real
import Proof.Sample.Acts
import Proof.Sample.Ball.Avx512y
namespace PQ.Dsa
theorem challenges_avx512y_16 {asm} : Code.dsa_avx512y ∈ asm → Listed asm (x86 16).target 64 (challenges "avx512y") :=
  .of (challenges_avx512y_16.eq ▸ List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_avx512y.acts _ rfl (by decide) (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 challenges_avx512y_16.real)
end PQ.Dsa
