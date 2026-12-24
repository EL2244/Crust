import MoulinUnaided.Carries.Statement.JoinedWhole
import MoulinUnaided.Proof.EngineWire.WholeBoard
/-! # A step of the protocol on the whole network acts on the board at most twice -/
noncomputable section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top)
open EngineWire (Limits Wider Asking)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (B : Adversary (joinedC Q Φ L₀ n).onBoard (Forgery τ))
omit s
theorem acts_joinedC (i k x c m) : ((joinedC Q Φ L₀ n).step i k x c m).Calls Sum.isRight 2 := by
  have h : ((m.1.step i k x).via (pass Q Γ)).Calls Sum.isRight (1 * 2) :=
    Prog.Calls.via (o := Sum.isRight) (fun y => by rcases y with (_ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (acts_step x)
  refine .ite trivial ?_
  cases asked x with
  | none =>
    show Prog.Calls _ (@ite _ True (propDecidable _) _ _) _
    rw [if_pos trivial]; exact h.map
  | some y => exact ⟨Nat.zero_le _, fun _ => .ite h.map trivial⟩
variable {f : Functions} {A : Adversary (Real (joinedC Q Φ L₀ n) (suite f)) (Forgery τ)} {m q : ℕ}
end MoulinUnaided.JoinedWhole
