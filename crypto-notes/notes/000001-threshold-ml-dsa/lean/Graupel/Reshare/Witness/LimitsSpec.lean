import Graupel.Reshare.Statement.Sound
/-! # Graupel's resharing: what the test on the lists does not give

Each control shows that a premise is needed, or that a plain reading of the test is false. -/
noncomputable section
namespace Graupel.Reshare.Limits
open Classical Finset Graupel.Reshare.Range Graupel.Reshare.ZeroRows Graupel.Proof Graupel.Proof.Bind
open scoped ENNReal

/-- On some halves that are not bad, with short errors and enough honest parties, false shares pass for sure. So the
loader's spread test is needed. -/
def SpreadNeeded : Prop := ∃ t H key c1 e F b, (H ⊆ Icc 1 128 ∧ t ≤ #H) ∧ ¬ Bad (2 ^ 92 + 2 ^ 22) c1 ∧
  (∀ r, Bind.norm (e r) ≤ 42200) ∧ Range.chance (vectors 46080) (Cheated t H key c1 e F b) = 1
/-- Below t honest new parties all lists pass, and the shares are a sharing of every key. So the claims on false shares
say nothing there. At 17 of 25 this begins with nine corrupt new parties. -/
def BelowThreshold : Prop := ∀ (t : ℕ) (H : Finset ℕ), H ⊆ Icc 1 128 → #H < t → ∀ c0 c1 F b,
  (∀ rho, Tested (Under (2 ^ 85)) t H c0 c1 F b rho) ∧ ∀ key, Shares t H F key
/-- For thresholds from 2 to 128, whatever list v party i has sent, some reply keeps it in place and passes the
party's test. So a party may store a false share, with which it then signs and deals. Shares are bound only among t or
more honest parties that accept one reply. -/
def OwnTest : Prop := ∀ (T N : ℕ) (i : Party) (v : Values), 2 ≤ T → T ≤ 128 → ∃ l, l i = v ∧ Reshare.Passes T N l
/-- True shares pass with no blinds at all. So the claims of ZeroRows and Sound do not see whether the lists hide the
errors. -/
def NoBlinds : Prop := ∀ t H key c1 e F, (∀ r, Bind.norm (e r) ≤ 42200) → Shares t H F key →
  Range.chance (vectors 46080) (Tested (Under (2 ^ 85)) t H (bodies key c1 e) c1 F fun _ _ => 0) = 1
/-- The vector whose one entry is (Q - 1) / 2. -/
def halfway : Fin 1 → ZMod Q := fun _ => (Q / 2 : ℕ)
/-- A vector with a small multiple need not be small, and it may pass often. So the range test alone is no range proof. -/
def NotSmall : Prop := Range.NearlyShort halfway ∧ ¬ Under (2 ^ 165) (halfway 0) ∧
  (1 / 2 : ℝ≥0∞) ^ 40 ≤ Range.chance (vectors 1) (PassesAll halfway fun _ _ => 128 * halfway 0)
end Graupel.Reshare.Limits
