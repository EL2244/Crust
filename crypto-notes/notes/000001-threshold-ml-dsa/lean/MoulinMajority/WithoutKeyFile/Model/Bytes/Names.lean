import MoulinMajority.Model.Bytes.Game
/-! # Names of stored shares in bytes and their numbers in the steps -/
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
variable {G : Setup} {α : Type}

/-- The wire's stored shares are those of l, and two have one name exactly when they have one number. -/
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Matches (w : Wires G) (l : List (Party G × KeyInfo)) : Prop := w.stored.map (fun x => (x.1, x.2.2.1)) = l ∧
  ∀ x ∈ w.stored, ∀ y ∈ w.stored, (x.2.1 = y.2.1 ↔ x.2.2.1 = y.2.2.1) ∧ (x.2.1 = y.2.1 ↔ x.2.2.1.runNo = y.2.2.1.runNo)
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.wireTied (k : Kit G) (α : Type) :
    Layer (Party G → Bytes) (Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) Bool :=
  { wire k α with last := fun _ s => .ask (.inl .look) fun y => .ret (decide (¬ WithoutKeyFile.ByteMove.Matches s y.2)) }
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.aboveTied (k : Kit G) (α : Type) :=
  (WithoutKeyFile.ByteMove.wireTied k α).comp ((vault false (Party G → Bytes) Bool).comp (core fun b _ => pure b))
end MoulinMajority.ByteMove
