import Sponge.SignerStmt
import Params
/-! The bound over the permutation at 2^64 calls. -/
namespace MlDsa.Signer
open Skel Sponge
theorem levelP {X : Type} (run : (St → St) → X → Exec) (off ε P) (h : BoundP run off Params.permCalls ε P) (strong) (A : AdvP X)
    (a : A.Budget (onCmd fun c => off c.2 c.1 + c.1.isXof + (c.1.bytes - 64)) 0) (b : A.Budget isPerm (2 ^ 64))
    (c : A.Budget (onCmd (·.1.isMake)) (2 ^ 10)) (d : A.Budget (onCmd (·.1.isSign)) (2 ^ 64)) (e : A.Budget (onCmd (·.1.bytes)) (2 ^ 70))
    (f : Ends (·.2.1.length ≤ 64) A) : let n := all (2 ^ 66) (2 ^ 10) (2 ^ 64)
    wins (fun π w c => step (run π c.2) w c.1) {} (won strong) A ≤
      lsum (List.range (2 ^ 10)) (fun g => ε 64 A g n strong + 1 / 2 ^ Params.level) + 1 / 2 ^ 174 ∧ ∀ g, P 64 A g n := by
  have w := h strong A _ _ _ _ _ a b c d e f
  have z : 4 * 2 ^ 64 = 2 ^ 66 := by decide +kernel
  rw [z] at w
  have u : ((all (2 ^ 66) (2 ^ 10) (2 ^ 64) : Nat) : Rat) / 2 ^ 255 + ((all (2 ^ 66) (2 ^ 10) (2 ^ 64) : Nat) : Rat) ^ 2 / 2 ^ 510 ≤
      1 / 2 ^ Params.level := by decide +kernel
  have v : term (2 ^ 64 + Params.permCalls * (2 ^ 10 + 2 ^ 64 + 1) + (2 ^ 70 + 64) / 136) ≤ 1 / 2 ^ 174 := by decide +kernel
  refine ⟨Rat.le_trans w.1 (Rat.le_trans (Rat.add_le_add_left.2 v) (Rat.add_le_add_right.2 (lsum_le fun g _ => ?_))), w.2⟩
  rw [Rat.add_assoc]
  exact Rat.add_le_add_left.2 u
end MlDsa.Signer
