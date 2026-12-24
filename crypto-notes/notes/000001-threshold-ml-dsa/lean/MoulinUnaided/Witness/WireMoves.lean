import MoulinUnaided.Statement.WireMoves
/-! # The count of moves under exchanged keys is no empty count -/
noncomputable section
namespace MoulinUnaided.WireMoves.Witness
open Classical Common Common.Threshold Common.Channels Moulin

abbrev κ₀ : Capsule Bool := ⟨Bool, Unit, Bool, (·, ()) <$> unif Bool, fun _ => pure (false, false), fun _ c => c⟩
abbrev σ₀ : Slots := ⟨1, 0, Fin.elim0, id, fun _ => rfl, fun s => s.elim0⟩
/-- One call for the public keys and one step. -/
def one (f : Functions) (Q : Caps) : Keyed (protocol Q) (suite f) κ₀ σ₀ Unit (Forgery τ) := fun _ => .ask (.inr .keys) fun _ =>
  .ask (.inl (.step 0 0 (.inl (.other (.keygen 0))))) fun _ => .ret ⟨⟨default, 0, ∅, 0⟩, [], ⟨[], 0, fun _ => false⟩⟩
/-- **Control.** This forger meets the premise at one move, and the forger on ideal keys does make one. -/
def Tight : Prop := ∀ f Q F₀, (∀ w, (one f Q w).Calls (Sum.elim (fun _ => true) fun _ => false) 1) ∧
  ¬ ∀ w, (alone (τ := τ) (Γ := suite f) F₀ (one f Q) w).Calls (fun _ => true) 0
theorem tight : Tight := fun _ _ _ => ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
  fun h => Nat.not_succ_le_zero 0 (h ((), fun _ => none) (fun _ => (true, ()), Fin.elim0)).1⟩
end MoulinUnaided.WireMoves.Witness
