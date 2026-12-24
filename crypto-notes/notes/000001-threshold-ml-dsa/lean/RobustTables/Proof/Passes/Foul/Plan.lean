import RobustTables.Statement.Sworn.Foul
import RobustTables.Proof.Blame.Counts

/-! # Few attempts that are not clean, on the runs that keep within the counts -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Blame (Count moveFee counting)
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-- The run of `Progress`. It gives the number of given attempts that are not clean, and the counts of calls. -/
def idealFoul (C C' : Finset p.Party) (Q : ℕ) (key : Key) (Z : X.Cheats) (next : Books p → Turn p) (n : ℕ) : X.Whole (ℕ × Count) := do
  let r ← played C C' Q key ((Firm.together C Z Q next n).serve (counting moveFee) 0)
  let m ← honestly C' key r.2.1 r.2.2.2 (r.1.1.1.given.map (·.attempt))
  pure (r.1.1.1.given.countP fun y => decide (¬ Clean C r.1.1.2 y.attempt (m y.attempt)), r.1.2)
/-- The mean number on the runs that keep within the counts, with no premise on other runs. -/
def FoulBudget : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q L : ℕ) (ε ρ : ℝ) (β : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → X.luck ε < 1 → 0 ≤ ρ → X.Audits next β ρ →
  mean (lazy (Luck.cellLaw H ν) (idealFoul C C' Q key Z next n) fun _ => none) (fun r => if r.2 ≤ (h, h', m) then ((min L r.1 : ℕ) : ℝ≥0∞) else 0) ≤
    .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + (L * X.slip ε h' m + (Q - L : ℕ) * levy ε h' m))
/-- The books give at most `Q` attempts, and at most `β` in each step, whatever answers the orders. -/
def GivenFew : Prop := ∀ (p : Profile) (X : Firm p) (Q β : ℕ) (next : Books p → Turn p) (n : ℕ), (∀ B b a, next B = .batch b a → (X.attempts b).length ≤ β) →
  Leaves (·.given.length ≤ min Q (β * n)) (coordinator X Q next n)
/-- The calls that the test for clean attempts reads. -/
def Leafy : X.Early → Prop | .leaf .. | .root .. => True | _ => False
/-- On these calls the first record holds nothing beyond the second. -/
def Back (T T' : X.Asked) : Prop := ∀ z y, Leafy z → T z = some y → T' z = some y

end RobustTables.Passes
