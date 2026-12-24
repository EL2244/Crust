import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
import Aggregate.Unregistered.Statement.Fidelity.Joint
import Aggregate.Unregistered.Statement.Fidelity.OpenDefs
/-! # The opening of the inner proof for unregistered keys, in the circuit

This module states what the circuit's rows force in the opening of the inner proof, in the form for unregistered keys.
The opening is that of section 9 of specs/aggregate-inner-proof.md, with the changes of section 5 of specs/unregistered-keys.md: group 0 has one claim and group
1 has seven. The statements compare `verify`,
which writes the rows, with `openingQ`, the verifier's listing of the opening. The last statement says that `verify`
meets the condition that the whole inner verifier asks of its opening part. -/
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Classical Finset

namespace Aggregate.Iop.Fidelity.Opening.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top (PcsClaim Tied IsClaim IsPoint)
open Aggregate.Iop.Inner (PointClaim)
open Aggregate.Iop.InnerGame.Any (openingQ)
open Aggregate.Iop.Fields (K E4)

/-- Assume `Tied X φ lb`, `Shifts X` and that the schedule `S` fits the parameters `P` and the column sets `ids₂`, `ids₃`.
Let the words `σ` meet the rows of `verify`, run on the caps `c1`, `c2`, `c3`, the claim `c` and the claims `cs`. Then
each opened row that `verify` records has a tree number from 1 to 5 and climbs, under the value of `salt`, to the cap
of that tree: `c1`, `c2`, `c3`, `r.capA` or `r.capB`, in this order. Further, take any trees `e` that hold the
recorded rows, any claim `pc` that `c` holds for group 0, and any seven claims `cl` that `cs` holds for group 1. Then
`openingQ` on `pc` and `cl` runs along `steps X φ S` from the state `m` to the state `m'` and ends with its output
`out`. -/
def OpenRowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4) (σ : ℕ → K)
    (S : Sched) (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (salt : ℕ → Lc R) (c1 c2 c3 : List (Lc R))
    (c : PcsClaim R) (cs : List (PcsClaim R)), Tied X φ lb → Shifts X → Fits X S P ids₂ ids₃ →
    SpecT X σ (verify X.O salt S c1 c c2 c3 cs) fun m r m' =>
      (∀ o ∈ r.opened.map (Opn.read σ), 1 ≤ o.tree ∧ o.tree ≤ 5 ∧ Climbed X S (fun l => vk σ (salt l))
        (([[], c1, c2, c3, r.capA, r.capB].getD o.tree []).map (vk σ)) o) ∧
      ∀ (Row T : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row) (out : T)
        (pc : PointClaim E4) (cl : Fin 7 → Inner.Claim E4), IsPoint φ σ P.g₀ c pc →
        List.Forall₂ (IsClaim φ σ P.g₁) cs (List.ofFn cl) → Shows σ wd e r →
        RunsQ X e (openingQ wd Ran.e4 P ids₂ ids₃ pc cl out) (steps X φ S) m out m'

/-- Assume that `K` is finite, that `Tied X φ lb` holds, and that the schedule `S` fits the parameters `P` and the column
sets `ids₂`, `ids₃`. Then `openingQ` follows `steps X φ S`: it takes exactly these steps, and uniform words give each
draw the distribution of its node in the listing. This holds for every reading `wd` of rows as words, every map `e4`
from four words to `E4`, every output, every claim `pc` of group 0 and all seven claims `cl` of group 1. -/
def OpenFollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] [Fintype K] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4)
    (S : Sched) (P : Open.Pins) (ids₂ ids₃ : Finset ℕ), Tied X φ lb →
    Fits X S P ids₂ ids₃ → ∀ (Row T : Type) [Inhabited Row] (wd : Row → ℕ → K)
      (e4 : (Fin 4 → K) → E4) (out : T) (pc : PointClaim E4) (cl : Fin 7 → Inner.Claim E4),
      FollowsQ (openingQ wd e4 P ids₂ ids₃ pc cl out) (steps X φ S)

/-- The schedule `S` hashes its trees with the tag, the row domain and the node domain of the size class `c`. For each `i`
from 1 to 5, entry `i` of the list `Ran.Any.sizes Z`, counted from 0, exists and is the shape of the tree `t = S.tree
i` for the inner proof `Z`. This shape is the cap's count of bits `b = capBits t.2.1 t.1`, a list of `t.1 - b` ones
for the steps below the cap, and `t.2.2`. -/
def Sized (S : Sched) (c : Ran.Any.Class) (Z : Digested) : Prop :=
  S.tag = c.treeTag ∧ S.dl = c.inner ∧ S.dn = c.node ∧ ∀ i, 1 ≤ i → i ≤ 5 →
    let t := S.tree i
    let b := capBits t.2.1 t.1
    (Ran.Any.sizes Z)[i]? = some (b, List.replicate (t.1 - b) 1, t.2.2)

/-- Assume `Tied X φ lb`, `Shifts X`, and that the opening part of the inner verifier's parts `Y` is `verify X.O salt S`.
Assume that `S` fits the opening's parameters `Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)` of the inner proof `Z` and
the column sets `Z.M.ids₂` and `Z.M.ids₃`. Assume also that `Sized S c Z` holds for the size class `c`. Then
`Top.Any.OpeningOk` holds for `Y`, `Z` and `c`, which is the condition that the whole inner verifier asks of its
opening part. It holds with the value of `salt` under the words `σ`, the reading `Out.read σ` of the output, and the
steps `steps X φ S`. -/
def OpenJointStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4) (σ : ℕ → K)
    (Q : Type) (Y : Top.Any.Parts R Q (Out R)) (S : Sched) (c : Ran.Any.Class) (Z : Digested) (salt : ℕ → Lc R),
    Tied X φ lb → Shifts X → Y.opening = verify X.O salt S →
    Fits X S (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ → Sized S c Z →
    Top.Any.OpeningOk X φ σ Y Z c (fun l => vk σ (salt l)) (Out.read σ) (steps X φ S)

end Aggregate.Iop.Fidelity.Opening.Any
