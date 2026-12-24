import Complete.Stmt
import Sponge.SignerStmt
/-! The statement of completeness over the random permutation. -/
namespace MlDsa.Signer
open Skel Params Sponge

/-- A call has faulted, or a key or a reply is empty. -/
def empty (w : World) : Bool :=
  w.fault || w.keys.any (·.1 == []) || w.log.any fun (_, ext, m, σ) => (if ext then m.length == 64 else signs m) && σ == []
/-- The game of SecureP, won by such a failure. -/
def AnswersP {X : Type} (run : (St → St) → X → Exec) (off : X → Cmd → Nat) (a : Nat) : Prop :=
  ∀ (A : Prog ((Cmd × X) ⊕ PQ) (Ans ⊕ St) Octets) (q k n ℓ : Nat), A.Budget (onCmd fun c => off c.2 c.1 + c.1.isXof) 0 → A.Budget isPerm q →
    A.Budget (onCmd (·.1.isMake)) k → A.Budget (onCmd (·.1.isSign)) n → A.Budget (onCmd (·.1.bytes)) ℓ → let c : Rat := all (4 * q) k n
    wins (fun π w c => step (run π c.2) w c.1) {} (fun _ w => .ret (empty w)) A ≤
      k * (1 / 2 ^ keyBits + c / 2 ^ callBits + c ^ 2 / 2 ^ 240) + term (q + a * (k + n) + ℓ / 136)
end MlDsa.Signer
