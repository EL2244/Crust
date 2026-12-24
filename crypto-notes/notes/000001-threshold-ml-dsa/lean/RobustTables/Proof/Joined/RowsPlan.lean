import RobustTables.Proof.Joined.Plan

/-! # The joined account of a run: steps on its rows -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Checks)

/-- If the rows are zero on the points of `j`, on any inputs, then bundles, later elements and the entry are true. -/
def RowsAny : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (W : J.World C)
  (G : J.R.Ground) (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) (h : (J.accounting C).Hand) (y : (J.accounting C).Part),
  X.Fine C U.1 ε → J.Ok C → Ties W G b → (∀ c, (h c).1 = hand U W j c) →
  Checks.Sound (G := (J.accounting C).toChecks) (flat C (joinedRun θ b j r)) h y →
    (∀ y ∈ r.said, let m := RobustTools.Wording.real W.2.words (y.1.sending C U.1 G b j)
      (∀ B ∈ θ b, (sentOf b j y.1 B).sum y.2 = (sentOf b j y.1 B).sum m) ∧ ∀ x, j ∈ (y.1.frame b (.inr x)).P → y.2 (.inr x) = m (.inr x)) ∧
    ∀ e ∈ r.entry, e = RobustTools.Tallying.real W.2.tally (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) ()
/-- The factors beside the key give the products of the row for a single element, on each hand. -/
def BesideKey : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] (C : Finset p.Party) (ε : ℝ) (b : Name) (j : p.Party) (u : J.R.Sight)
  (m : J.R.Msg) (x : J.R.Pos) (v : J.Held), X.Ok ε → J.Ok C →
  ∑ s ∈ J.R.zone b, ∑ k ∈ range 2816, besideKey b j u x s k v * (startOn b u v).Y s k = ((onElement b j u m x).prods.map fun y => y.1 v * y.2 v).sum

end RobustTables.Knots
