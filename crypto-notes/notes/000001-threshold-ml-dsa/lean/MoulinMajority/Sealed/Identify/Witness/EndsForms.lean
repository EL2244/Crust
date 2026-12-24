import MoulinMajority.Sealed.Identify.Signs
import MoulinMajority.Sealed.Identify.Witness.EndsStatement
/-! # The signature of the witness is the one that `Identify/Signs` tests -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Correct (Short offset)

/-- The test of `Identify/Signs` reads these values. -/
def Forms : Prop := ∀ (G : Setup) (V : Type) st (q : Party G → Desk G V) τ t c p part ts m got, Outcome.signs st q τ (.phase t c p part ts m got) =
  (fun r => r.elim True fun (A, y, σ, taken, ok) => let nonce := both (fun k => (whole q t c (.nonce τ) k).2) + part τ
    taken → ∃ s, Through st A p.key s ∧ σ.z = nonce.1 + offset y.k + scale y.c (modq s.1) ∧ (Short A s nonce y σ → ok)) <$> formed t p part ts m got τ
theorem Witness.same_signature : Forms := fun G V st q τ t c p part ts m got => by
  simp only [Outcome.signs, formed, _root_.map_bind]
  refine congrArg _ (funext fun A => congrArg _ (funext fun mu => congrArg _ (funext fun pick => ?_)))
  generalize pick τ = x
  generalize Option.map _ (ts.idxOf? τ) = y
  cases x <;> cases y <;> rfl
end MoulinMajority.Sealed.Identify
