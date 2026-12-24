import Sponge.Def
import Signer.Stmt
/-! The signer in the model of the random permutation. -/
namespace MlDsa.Signer
open Skel Sponge

variable {X : Type} (run : (St → St) → X → Exec) (off : X → Cmd → Nat)
abbrev AdvP (X : Type) := Prog ((Cmd × X) ⊕ PQ) (Ans ⊕ St) Forgery
def Cmd.bytes : Cmd → Nat | .sign _ _ _ msg _ => msg.length | _ => 0
/-- For all adversaries with q calls of the permutation, k keys, n further calls on messages of ℓ bytes in all, at most m bytes in each
message and in the forged one, and no command that off refuses. a bounds the calls of the permutation for an entry and for the test, beside one for each 136 bytes of a message. -/
def BoundP (a : Nat) (ε : Nat → AdvP X → Nat → Nat → Bool → Rat) (P : Nat → AdvP X → Nat → Nat → Prop) : Prop :=
  ∀ strong (A : AdvP X) (q k n ℓ m : Nat), A.Budget (onCmd fun c => off c.2 c.1 + c.1.isXof + (c.1.bytes - m)) 0 → A.Budget isPerm q →
    A.Budget (onCmd (·.1.isMake)) k → A.Budget (onCmd (·.1.isSign)) n → A.Budget (onCmd (·.1.bytes)) ℓ →
    Ends (·.2.1.length ≤ m) A → let c := all (4 * q) k n
    wins (fun π w c => step (run π c.2) w c.1) {} (won strong) A ≤
      lsum (List.range k) (fun g => ε m A g c strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 510) +
        term (q + a * (k + n + 1) + (ℓ + m) / 136) ∧ ∀ g, P m A g c
def SecureP (a : Nat) (red : Nat → AdvP X → Nat → Red) : Prop :=
  BoundP run off a (fun m A g _ => (red m A g).adv) fun m A g c => ∀ sb M t, Prog.Budget (fun _ => 1) ((red m A g).solve sb M t) c
end MlDsa.Signer
