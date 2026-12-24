import Aggregate.Unregistered.Statement.Inner.Tables10
import Aggregate.Unregistered.Statement.Inner.Tables6
import Aggregate.Unregistered.Statement.Inner.Tables8
import Aggregate.Unregistered.Statement.Inner.Top
/-! # The inner proof for unregistered keys at its pinned tables

This module states three claims on the inner proof for unregistered keys, for the size classes nu = 6, 8 and 10 with
their pinned parameters and tables. The first says that the tables pass the tests of shape and meet `Means` and
`Solves`. The second is round-by-round soundness at error 2^-218, and the third is a control on a true witness.
Neither of these two takes a premise on the tables. The verifier is that of section 5 of specs/unregistered-keys.md. -/
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Fields

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Inner.Any

open Aggregate.Iop.Fields (K)

/-- The three size classes nu = 6, 8 and 10. Each is a pair of its pinned parameters and its decoded tables. -/
def pinnedClasses : List (Pins × Pin.Tabs) := [(any6, Pin.tabs6), (any8, Pin.tabs8), (any10, Pin.tabs10)]

/-- The inner proof of size class `c` on the statement `l`, with `ids₁` as the column numbers of the slot oracle. It takes
the parameters `c.1`. It takes the rows `c.2.rm Fields.β l.s`, which the tables of the class give at the count `l.s`
of used slots. -/
noncomputable def pinnedInner (c : Pins × Pin.Tabs) (ids₁ : Finset ℕ) (l : KInner) : Digested :=
  ⟨c.1, c.2.rm β l.s, ids₁, l⟩

/-- The column numbers of the slot oracle that are sent: 0 to 99, 103, 107 and 111 to 127 (section 5 of specs/unregistered-keys.md). The claims on size classes
below hold for any set of columns under 128, so they cover this
set. -/
def cols₁ : Finset ℕ := range 100 ∪ {103, 107} ∪ Ico 111 128

/-- The list of the statement `l` has at least 1 and at most 2^n - 16 records. The upper bound is the most signatures that
an inner proof with 2^n slots holds, since 16 slots are spare (sections 1 and 3 of specs/unregistered-keys.md). -/
def Listed (n : ℕ) (l : KInner) : Prop := 1 ≤ l.list.length ∧ l.list.length ≤ 2 ^ n - 16

/-- The set `cols₁` has 119 elements, all below 128. Further, take any size class `c` in `pinnedClasses`, any set `ids₁`
of columns below 128 and any statement `l` with `Listed c.1.n l`, and put `S = pinnedInner c ids₁ l`. Then `S` passes
the tests of shape `Fits`. Its rows `S.M` have the intended meaning, as `Means` states it at `c.1.t`. True checks have
true rows, as `Solves` states it at `c.1.t` and `c.1.g₁`. -/
def PinnedTablesStmt : Prop :=
  cols₁.card = 119 ∧ cols₁ ⊆ range 128 ∧ ∀ c ∈ pinnedClasses, ∀ ids₁ l, Listed c.1.n l → ids₁ ⊆ range 128 →
    let S := pinnedInner c ids₁ l
    S.Fits ∧ S.M.Means c.1.t ∧ S.M.Solves c.1.t c.1.g₁

/-- This claims round-by-round soundness of the inner proof at the pinned tables, with no premise on these tables. Take
any size class `c` in `pinnedClasses`, any set `ids₁` of columns below 128, any statement `l` with `Listed c.1.n l`
and any table `f₁` sent as the slot oracle, and put `S = pinnedInner c ids₁ l`. Assume that no candidate witness in
`S.list f₁` has slots that are `Good` for `l`. Then the protocol tree `S.parts.tree f₁` is `Doomed` at error 2^-218,
for the goal that every claim that leaves holds on `S.data`. -/
def PinnedStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l (f₁ : Tab K), Listed c.1.n l → ids₁ ⊆ range 128 →
    let S := pinnedInner c ids₁ l
    (∀ a ∈ S.list f₁, ¬ l.Good (S.slotsOf a)) →
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.data) (S.parts.tree f₁)

/-- This is a control for `PinnedStmt`: the protocol tree of a committed true witness is not `Doomed`. Take any size class
`c` in `pinnedClasses`, any set `ids₁` of columns below 128, any statement `l` with `Listed c.1.n l` and any tables
`a` and `f₁`, and put `S = pinnedInner c ids₁ l`. Assume that `a` is nonzero, lies `On` the columns `ids₁` of
`c.1.g₀`, and is committed by `f₁` in the sense of `Commits`. Assume also that `a` meets `Circuit`, `Ring`, `Tie` and
`Pub` of `S.parts`, and that its slots are `Filled` for `c.1.n` and `l.s`. Then the protocol tree `S.parts.tree f₁` is
not `Doomed` at error 2^-24, for the goal that every claim that leaves holds on `S.data`. -/
def PinnedLiveStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ ids₁ l (a f₁ : Tab K), Listed c.1.n l → ids₁ ⊆ range 128 →
    let S := pinnedInner c ids₁ l
    On c.1.g₀ ids₁ a → a ≠ 0 → Commits cm c.1.g₀ ids₁ a f₁ →
    S.parts.Circuit a → S.parts.Ring a → S.parts.Tie a → S.parts.Pub a → Filled c.1.n l.s (S.slotsOf a) →
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.data) (S.parts.tree f₁)

end Aggregate.Iop.Inner.Any
