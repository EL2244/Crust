import Aggregate.Unregistered.Statement.Inner.Pinned
/-! # Honest filling of an inner proof for unregistered keys

This module states completeness claims for the slot oracle O1 of the inner proof for unregistered keys (sections 3 to 5 of specs/unregistered-keys.md).
`FillStmt` says that signatures which `VK` accepts give digest words and a table that meet
the listed conditions of the inner verifier. `FillExtStmt` says that they give a good table, which each committing
word lists and whose check is not doomed. -/
open Aggregate.Circuit.Ring Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KOk (IsExpandA VK unpackK blockL)

namespace Aggregate.Iop.Inner.Any.Fill

open Aggregate.Iop.Fields (K)

/-- The list `l` meets `Listed` for the size class `n`. For each slot `j` with 16 <= `j` < `l.s`, the predicate `VK`, with
`eA` as the expansion of the matrix A, accepts the signature `σ j` on the key `l.pk j` and the message hash `l.mu j`. -/
def Votes (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (n : ℕ) (l : KInner) (σ : ℕ → List Octet) : Prop :=
  Listed n l ∧ ∀ j ∈ Ico 16 l.s, VK eA (l.pk j) (l.mu j) (σ j)

/-- `clear k x`, the digest word at word `x` of the plane block of spare slot `k`, is zero outside the 2,928 places of the
ring digest. These places are blocks 7 to 14 for `k` < 16 and blocks 20 to 24 for `k` < 11. Word `x` lies in block
floor(`x` / 16). -/
def Sent (clear : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ k x, ¬ ((k < 16 ∧ x / 16 ∈ Icc 7 14) ∨ (k < 11 ∧ x / 16 ∈ Icc 20 24)) → clear k x = 0

/-- The slots `T` hold the signatures `σ`. For each slot `j` with 16 <= `j` < `l.s`, `unpackK` returns `σ j` from the key
`l.pk j`, the message hash `l.mu j` and the digits read from the plane block of `T j`. -/
def Carries (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (l : KInner) (σ : ℕ → List Octet) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ j ∈ Ico 16 l.s, unpackK eA (l.pk j) (l.mu j) (ofParts (digit (blockL (T j)))) = σ j

/-- Let `eA` meet `IsExpandA`, let `c` be one of `pinnedClasses`, and let the list `l` and the signatures `σ` meet
`Votes`. Then there exist digest words `clear` and a table `a` with the following properties, where `S` is the inner
proof's instance for `c`, the columns `cols₁` and `l` with these digest words. The words `clear` meet `Sent`, and `a`
is nonzero and lies on the columns `cols₁`. The table `a` meets the conditions `Circuit`, `Ring`, `Tie` and `Pub` of
`S.parts`. Its slots meet `Filled` for the count `l.s` and carry the signatures `σ`. -/
def FillStmt : Prop :=
  ∀ eA, IsExpandA eA → ∀ c ∈ pinnedClasses, ∀ l σ, Votes eA c.1.n l σ →
    ∃ clear a, let S := pinnedInner c cols₁ { l with clear := clear }
      Sent clear ∧ On c.1.g₀ cols₁ a ∧ a ≠ 0 ∧ S.parts.Circuit a ∧ S.parts.Ring a ∧ S.parts.Tie a ∧ S.parts.Pub a ∧
        Filled c.1.n l.s (S.slotsOf a) ∧ Carries eA l σ (S.slotsOf a)

/-- Let `eA` meet `IsExpandA`, let `c` be one of `pinnedClasses`, and let `l` and `σ` meet `Votes`. Then there exist
digest words `clear` that meet `Sent` and a table `a` whose slots carry `σ` and are `Good` for `S.l`, where `S` is the
inner proof's instance for `c`, `cols₁` and `l` with these digest words. Some word `f₁` commits `a` on the columns
`cols₁`. For every such `f₁`, the table `a` lies in the list of candidate tables `S.list f₁`. For every such `f₁`, the
check `S.parts.tree f₁` is not `Doomed` at the bound 2^-24, for the goal that all claims that leave hold on `S.data`. -/
def FillExtStmt : Prop :=
  ∀ eA, IsExpandA eA → ∀ c ∈ pinnedClasses, ∀ l σ, Votes eA c.1.n l σ →
    ∃ clear a, let S := pinnedInner c cols₁ { l with clear := clear }
      Sent clear ∧ Carries eA l σ (S.slotsOf a) ∧ S.l.Good (S.slotsOf a) ∧
        (∃ f₁, Commits cm c.1.g₀ cols₁ a f₁) ∧ ∀ f₁, Commits cm c.1.g₀ cols₁ a f₁ → a ∈ S.list f₁ ∧
          ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.data) (S.parts.tree f₁)

end Aggregate.Iop.Inner.Any.Fill
