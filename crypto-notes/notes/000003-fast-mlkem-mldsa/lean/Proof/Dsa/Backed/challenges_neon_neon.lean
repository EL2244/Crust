import Proof.Dsa.Backed.challenges_neon_neon.Real
import Proof.Sample.Acts
import Proof.Sample.Ball.Neon
namespace PQ.Dsa
theorem challenges_neon_neon {asm} : Code.dsa_sample_neon ∈ asm → Listed asm (neon).target 160 (challenges "neon") :=
  .of (challenges_neon_neon.eq ▸ List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_cons.2 ⟨Sample.Ball.challenge_neon.acts _ rfl (by decide) (by decide),
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (List.all_eq_true.2 challenges_neon_neon.real)
end PQ.Dsa
