import Block.Statement.Wire
import Common.Tools.Calls
/-! # The premises of the claims on real messages can be met

An adversary with one move of each kind meets them. That the game on real messages can be won is not shown here. -/
noncomputable section
namespace Block.Wire.Witness
open Common Common.Threshold Common.Channels Moulin
open MoulinTracked.Signer (Kit)

/-- One call of `H`, one step that asks a party to join a session, one call for the coin and one call of the hash of commitments. -/
def probe [Kit] (f : Functions) (Q : Caps) : Adversary (Real (protocol Q) (suite f)) (Forgery τ) := fun _ => do
  let _ ← call (Move.oracle (S := Real (protocol Q) (suite f)) (.hash []))
  let _ ← call (Move.step (S := Real (protocol Q) (suite f)) 0 0 (.inl (.other (.coin 0 0))))
  let _ ← call (Move.ideal (S := Real (protocol Q) (suite f)) none (.inl (.coin 0)))
  let _ ← call (Move.ideal (S := Real (protocol Q) (suite f)) none (.inr (.G (0, 0) 0 default)))
  pure ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩
/-- The counts hold for this adversary, and the caps allow `2^52` blocks of 238 attempts. -/
def Meets : Prop := (∀ [Kit] f Q, Q.names = 1 → Within f Q (probe f Q) 4096 1 2) ∧ 238 * 2 ^ 52 ≤ 2 ^ 60

theorem meets : Meets := by
  refine ⟨fun f Q h => ⟨h, by norm_num, by norm_num, ⟨fun _ => Prog.Calls.mono (a := 1) ?_ (by norm_num),
    fun _ => Prog.Calls.mono (a := 1) ?_ (by norm_num)⟩, fun _ => ?_, fun _ => ?_, by norm_num⟩, by norm_num⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
end Block.Wire.Witness
