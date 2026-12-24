import MoulinMajority.Sealed.OnBytes.Statement
/-! # A control on keys and shares for the sealed game on bytes

Each kind of guess can be right within the budget. The adversary takes no step and makes no call: it names a fixed value, which is right
with a chance above 0. So the control tests the goal and not the layer. It bounds no chance from below beyond 0, and it shows no loss of a
share outside the budget. The caps are met for one step alone and for shares alone. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof

/-- Under the premises, and beside as many corrupt parties as the committee bears, a guess of a share modulo P and one modulo q are each right
with a chance above 0. With three honest parties, so is the guess of the secret 0 for a key. -/
def SecretFalls : Prop := (∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ no : ℕ) (x : Both Fp) (w : Vec 5 Fq),
    Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 1) 1 ∧ N.Apart ∧ 0 < G.f N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧
    0 < exposureOnBytes N (fun _ => pure (.modP no x)) ∧ 0 < exposureOnBytes N fun _ => pure (.modQ no w)) ∧
  ∃ (G : Setup) (N : Setting G Unit) (no : ℕ), G.Ok ∧ N.Apart ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch N.form.driver 0 ∧
    0 < exposureOnBytes N fun _ => pure (.key no 0)
end MoulinMajority.Sealed.OnBytes
