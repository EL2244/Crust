import Aggregate.Inner.Statement.RingTables10
import Aggregate.Inner.Statement.RingTables12
import Aggregate.Inner.Statement.RingTables8
import Aggregate.Inner.Statement.VerifierBase
/-! # Inner proofs at the fixed tables of the three size classes: statements

This module states one claim on the tables that each size class of the inner proof with the ring digest fixes, at
nu = 8, 10 and 12. It concerns two hypotheses: that the arithmetic table's rows make the checks of section 5
of specs/aggregate-inner-proof.md, and that true checks have true rows. These checks and the
fixed tables of section 6 carry the changes in section 1 of the variants' specification. `PinnedTablesStmt` claims that these tables satisfy `Fits`,
and that they satisfy both hypotheses when `Counted` holds. The generic claim `BaseStmt` has the first hypothesis among its premises and bounds a round's error by 2^-218,
as in section 11 of specs/aggregate-inner-proof.md. -/
open Aggregate.Iop.Inner.Tables

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Fields (K)

/-- The three size classes of the inner proof with the ring digest, for nu = 8, 10 and 12. Each element pairs the class's fixed parameters with its decoded
tables. -/
def pinnedClasses : List (Pins × Tabs) :=
  [(pins8, tabs8), (pins10, tabs10), (pins12, tabs12)]

/-- The inner proof's setting, with its digest words, for a size class `c`, a statement `l`, a count `s` of used slots and
a message table `msg`. It takes the class's parameters and builds the arithmetic table's rows from the tables at
`Fields.β`, the bitmap `l.bm` and `s`. The set `ids₁` of column numbers is passed through unchanged. -/
noncomputable def pinnedInner (c : Pins × Tabs) (ids₁ : Finset ℕ) (l : Decode.InnerStmt) (s : ℕ)
    (msg : ℕ → ℕ → BitVec 64) : Statement := ⟨c.1, c.2.rm Fields.β l.bm s, ids₁, l, msg⟩

/-- For each size class, each statement `l`, count `s` and message table `msg`, the setting `pinnedInner` passes the
shape's tests. This holds when `s` has at most n + 1 bits, the bitmap lies within the 2^n slots, and `ids₁` lies below
2^kappa of group 0. If moreover the count agrees with the bitmap, the rows make exactly the checks of section 5 of specs/aggregate-inner-proof.md, with the
changes in section 1 of the variants' specification. Under the same condition, rows exist that satisfy the checks whenever the checks hold. -/
def PinnedTablesStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l s msg, s < 2 ^ (c.1.n + 1) → l.bm ⊆ range (2 ^ c.1.n) →
    ids₁ ⊆ range (2 ^ c.1.g₀.kappa) →
    let S := pinnedInner c ids₁ l s msg
    S.Fits ∧ (S.Counted → S.M.Means l c.1.t ∧ S.M.Solves l c.1.t c.1.g₁)

end Aggregate.Iop.Inner
