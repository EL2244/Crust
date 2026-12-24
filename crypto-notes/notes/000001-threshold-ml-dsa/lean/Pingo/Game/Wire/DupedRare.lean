import Pingo.Game.Wire.Events

/-! # Pingo: the bound on false proofs that pass, as the sum of the five events uses it -/
noncomputable section
namespace Pingo.Game
open Common Coin
open scoped ENNReal

/-- **A false proof passes rarely.** The tapes are fixed, and the program makes at most `Q` calls of oracles. -/
def DupedRare : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (T : Tapes Γ) (α : Type) (p : Common.Prog (Cal Γ) Cal.Ans α) (Q : ℕ),
  Lasting.OnLine Γ.row → Law.Calls (fun | .fips _ | .mint _ => true | _ => false) p Q →
  (rom Γ).law ((fun r => r.2.Duped C T ∧ ¬ r.2.Clash) <$> p.serve logged []) True ≤ 2 * Q / (prime : ℝ≥0∞)
end Pingo.Game
