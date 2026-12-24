import Refine.OwnKeys.Secrecy
import Refine.OwnKeys.Proof.RawReal
/-! # The bound on secrecy, against an adversary that reads the bytes of the hash -/
namespace Refine.OwnKeys.Raw.Main
variable {N : ℕ}
theorem reads (hN : N ≤ 128) (cx : Long) : Reads hN cx := Raw.reads hN
theorem real (hN : N ≤ 128) (k : MlKem) (cx : Long) : Real (N := N) k cx := Raw.real hN k cx
theorem secrecy (hN : N ≤ 128) (k : MlKem) (cx : Long) : Hidden hN k cx := fun X hX 𝒜 q hq => by
  rw [reads, reads]
  exact secrecy_code hN k cx X hX _ q (calls_plain 𝒜 q hq)
end Refine.OwnKeys.Raw.Main
