import Refine.MoulinMajorityFull.Stock.Circuits.Main
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Forgery
/-! # Controls for the claims on forgery by the verifier of FIPS 204

Statement states the programs, the plays and the claims. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open moulin_majority_full.ring (heldExt_tables heldExt_laws)

/-- The program that panics fails the claims. -/
theorem panic_fails (N : ℕ) : PanicFails N := panicFails N
/-- The program that stores the zero key never breaks, and fails them by a forgery once a process may take one call. -/
theorem forgery_fails (N : ℕ) (hN : 1 ≤ N) : ForgeryFails N := forgeryFails hN
/-- The quantum clause of these controls is a part of the plain bound at circuits, and the translated Signer meets it. -/
theorem quantum_clause_met : QuantumClauseMet := ⟨fun _ _ _ => quantum_of, fun hw =>
  ⟨fun E a b N => quantum_of ((Circuits.bound_at_circuits hw).1 E a b N).defeated,
    fun C N => quantum_of ((Circuits.bound_at_circuits hw).2 C N).defeated⟩⟩
/-- The program that refuses each start meets the claims. -/
theorem refusal_meets (N : ℕ) : RefusalMeets N := refusalMeets N
/-- The translated Signer follows the game. -/
theorem signer_follows : SignerFollows := fun hw => ⟨follows hw, fun C => follows hw _ (heldExt_tables C) (heldExt_laws C)⟩
/-- A program that follows the game meets the bounds. -/
theorem following_bounds : FollowingBounds := followingBounds
/-- The program that refuses each start does not follow the game. -/
theorem refusal_fails : RefusalStrays := refusal_strays
end Refine.MoulinMajorityFull.Stock.Controls
