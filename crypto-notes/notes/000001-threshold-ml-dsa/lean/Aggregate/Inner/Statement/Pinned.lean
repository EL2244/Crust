import Aggregate.Inner.Statement.Tables10
import Aggregate.Inner.Statement.Tables12
import Aggregate.Inner.Statement.Tables8
import Aggregate.Inner.Statement.Verifier
/-! # Inner proof statements at the fixed tables of the three size classes

This module states the round-by-round soundness of the inner proof for each of the three size classes (ν = 8, 10 and
12), with the parameters and generated tables of that class. It gives the general statements a concrete form, so that
the two premises on the tables become a separate claim. One premise says that the rows of the arithmetic table mean
the checks of section 5 of specs/aggregate-inner-proof.md, and the other says that true checks have true rows. A
further statement is a control: on honest data the verifier's tree is not doomed, so the conclusion of soundness does
not hold trivially. -/
open Aggregate.Iop.Fields Aggregate.Iop.Inner.Tables Aggregate.Iop.Mod.Tables

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Fields (K)

/-- The list of the three size classes, ν = 8, 10 and 12. Each element pairs the class's fixed parameters with its decoded
tables. -/
def pinnedClasses : List (Pins × Tabs) :=
  [(pins8, tabs8), (pins10, tabs10), (pins12, tabs12)]

/-- This is the inner proof of size class `c`, with the parameters `c.1`, the set `ids₁`, the statement `l` and the
message words `msg`. Its row machine is the one that the tables `c.2` give for `Fields.β`, the bitmap `l.bm` and the
absorbed count `s`. The function `itemLen pinned c.2.n c.2.nq` replaces the item lengths of that machine. -/
noncomputable def pinnedInner (c : Pins × Tabs) (ids₁ : Finset ℕ) (l : InnerStmt) (s : ℕ)
    (msg : ℕ → ℕ → BitVec 64) : Statement :=
  ⟨c.1, { c.2.rm β l.bm s with len := itemLen pinned c.2.n c.2.nq }, ids₁, l, msg⟩

/-- This claim covers each size class `c` in `pinnedClasses` and the inner proof `S` that `pinnedInner` builds for it. It
assumes that the count `s` is below 2^(n + 1), that the bitmap `l.bm` lies within 2^n offsets, and that `ids₁` lies
below 2^kappa of group 0. It claims that `S` passes the tests of shape (`Fits`). If `S.Counted` holds, it also claims
that the rows of `S.M` mean the checks of section 5 of specs/aggregate-inner-proof.md (`Means`). Under the same
condition it claims that true checks have true rows (`Solves`). -/
def PinnedTablesStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l s msg, s < 2 ^ (c.1.n + 1) → l.bm ⊆ range (2 ^ c.1.n) →
    ids₁ ⊆ range (2 ^ c.1.g₀.kappa) →
    let S := pinnedInner c ids₁ l s msg
    S.Fits ∧ (S.Counted → Means pinned S.M l c.1.t ∧ Solves pinned 6 S.M l c.1.t c.1.g₁)

/-- This is the round-by-round soundness of the inner proof at each class's fixed tables. It takes the same ranges on `s`,
the bitmap and `ids₁` as `PinnedTablesStmt`, and it assumes that a counted statement carries its messages. It also
assumes that no candidate witness in the list `S.old.list f₁` has slots that are both `Good` and `Clear`. It claims
that the verifier's tree on `f₁` is doomed with error 2^-218 for the event that every claim it leaves holds on the
data. -/
def PinnedStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l s msg (f₁ : Tab K), s < 2 ^ (c.1.n + 1) →
    l.bm ⊆ range (2 ^ c.1.n) → ids₁ ⊆ range (2 ^ c.1.g₀.kappa) →
    let S := pinnedInner c ids₁ l s msg
    (S.Counted → S.Messages) →
    (∀ a ∈ S.old.list f₁, ¬ (Good pinned l (S.old.slotsOf a) ∧ Clear pinned l (S.old.slotsOf a))) →
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.old.data)
      (S.parts.tree f₁)

/-- This is the control for `PinnedStmt` at the fixed tables of each size class: honest data do not give a doomed tree. It
assumes that the bitmap `l.bm` lies within 2^n offsets, that `ids₁` lies below 2^kappa of group 0, and that
`S.Counted` holds. It takes a nonzero table `a` on group 0 for `ids₁` that `f₁` commits under the code, that meets
`Circuit`, `Ring` and `Tie`, and whose slots are `Filled` for the count `s`. It claims that `a` lies in the list
`S.old.list f₁` of candidate witnesses. It also claims that the verifier's tree on `f₁` is not doomed at error 2^-24
for the event that every claim it leaves holds on the data. -/
def PinnedLiveStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l s msg (a f₁ : Tab K), l.bm ⊆ range (2 ^ c.1.n) →
    ids₁ ⊆ range (2 ^ c.1.g₀.kappa) →
    let S := pinnedInner c ids₁ l s msg
    S.Counted → On c.1.g₀ ids₁ a → a ≠ 0 → Commits cm c.1.g₀ ids₁ a f₁ →
    S.parts.Circuit a → S.parts.Ring a → S.parts.Tie a → Filled pinned c.1.n s (S.old.slotsOf a) →
    a ∈ S.old.list f₁ ∧ ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ))
      (fun out => ∀ x ∈ out, x.Holds S.old.data) (S.parts.tree f₁)

end Aggregate.Iop.Mod
