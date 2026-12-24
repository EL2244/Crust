import MoulinBinary.JoinReal
import MoulinProg.OAsm
/-! Assemble on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor

/-- **A signature that the binary returns passes the verifier, unless a stream runs out.** -/
theorem asm_ran {B : Binary Unit} {F} (h : InPlace B (fun _ => JCode.j_asm) (fun _ => True) F) (inp msg : Bytes) (hb : IsBytes inp) :
    ∃ σ, Ran B (fun _ => JCode.j_asm) () [[], [], inp, msg, [], []] (· = [.reply σ []]) ∧ (σ = [] ∨
      Gives keccakOracle (Fips.verify (inp.take 1952) msg σ) (some true) ∨ Gives keccakOracle (Fips.verify (inp.take 1952) msg σ) none) := by
  obtain ⟨σ, a, b⟩ := JPf.asm_valid keccakOracle [] [] inp msg [] [] hb
  exact ⟨σ, ran_of h (fun _ => rfl) a (by rw [a]; simp), b⟩

end Threshold.Moulin.On
