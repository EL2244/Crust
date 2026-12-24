import MoulinHelped.Sealed.OnBytes.Statement
/-! # A control on keys and shares for the sealed game of helped Moulin on bytes

Each kind of guess can be right within the budget. The adversary takes no step and makes no call: it names a fixed value, which is right
with a chance above 0. So the control tests the goal and not the layer. It bounds no chance from below beyond 0, and it shows no loss of a
share outside the budget. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof MoulinMajority

/-- Under the premises, and beside as many corrupt parties as the committee bears, the guess of the secret 0 for a key, a guess of a share modulo P and one
modulo q are each right with a chance above 0. -/
def SecretFalls : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ no : ℕ) (x : Both Fp) (w : Vec 5 Fq),
  Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧ 0 < G.f N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧
  ∀ a ∈ [Guess.key no 0, .modP no x, .modQ no w], 0 < exposureOnBytes N fun _ => pure a
end MoulinHelped.Sealed.OnBytes
