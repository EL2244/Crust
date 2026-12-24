import Graupel.Turns.Keys.Proof.OnRequest
import Graupel.Turns.Keys.Strong.Proof.Zero.Plan
/-! # After key generation, the strong forms of form 0 by turns: the bounds from the step to Graupel -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero

theorem unforgeable_of_parts (step : FromGraupel) (counts : Counts) (relays : Relays) (plain : Plain.Unforgeable) : Unforgeable :=
  fun form o k x u y v E F Z C ε qH M n room most all few e r => by
  have whole (A) (w : Bounded o A qH M) (short : ∀ i, Common.Leaves (·.2.2.length ≤ n) (A i)) :
      chance F Z o C k.test (goal F Z form) A ≤ limit F Z o C form n x y (k.error ε) qH M A := by
    obtain ⟨few', keep, a⟩ := step form E F Z o C A qH M w
    have b := counts form E F Z o C k ε A e r
    have c := (plain form o .passed x u y v E _ _ _ C ε _ M n (room.trans most) all (Nat.lt_succ_of_le few) e r).1 _ few' (keep n short)
    unfold limit
    unfold Plain.limit Plain.terms' Graupel.bound at c ⊢
    dsimp only [Count.test, Count.error] at c
    dsimp only at a ⊢
    linarith
  have back (A) := relays E F Z o C A
  exact ⟨whole, fun A w short => ((back A).1 ..).trans_le (whole _ ((back A).2.1 _ _ w) ((back A).2.2 n short))⟩
end Graupel.Turns.Keys.Strong.Zero
