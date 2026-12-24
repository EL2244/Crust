import Ml87.Glaze.Centred.Game.Proof.Premises.Blocks
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Orders` at the constants of ML-DSA-87.
/-! # Sessions: numbers of attempts -/
namespace Glaze.Game.Sess
variable {Γ : Setting} {B : Order Γ} {b b' n n' : ℕ}

theorem number_inj (h : n < B.K) (h' : n' < B.K) (e : B.number b n = B.number b' n') : b = b' ∧ n = n' := B.number_inj h h' e
/-- Within one block the number gives the attempt. -/
theorem number_right (e : B.number b n = B.number b n') : n = n' := Nat.add_left_cancel e
theorem number_lt (h : b < B.blocks) (hn : n < B.K) : B.number b n < B.size := B.number_lt h hn

end Glaze.Game.Sess
