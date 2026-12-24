import Mathlib
/-!
# Four short bounds on seeds

A *seed* is a value that any quorum of `q` among `N` parties opens from their votes, and that fewer cannot predict.
At most `f` parties are corrupt. The usual case is `q = N - f`.

1. **Low degree.** Releases that are polynomials of low degree in one fixed state run out.
2. **Pins.** If every certificate that passes gives the same value, public data and `q - f` shares fix that value.
   If moreover each vote is judged alone, the check binds each share.
3. **A late vote.** If secrets are linear and a vote is judged alone by recomputing hashes, the pins for a party that
   slept through the set-up have `f + 1` makers, and its vote holds `f + 1` values.
4. **Release.** Each party whose vote counts but holds nothing secret lowers the release point by one vote.

Part 2 speaks of perfect binding and unbounded observers, so binding or hiding against bounded attackers lies outside
it. Part 3 treats the hash as ideal: a pin binds its value exactly and shows nothing of it. Part 1 gives an explicit
opening, so it also reaches bounded attackers. Part 4 does so only if `opn`, `own` and `late` are efficient, as in BLS with
revealed shares. A `late` that inverts a public pin or public key share meets its premises too, and gives no such attack.
-/
noncomputable section
namespace LowerBounds.Seeds
open Finset Module
open scoped Classical

/-! ## Low degree -/

/-- The values released before round `v`, as functions of the state. -/
def released {F : Type} [Field F] {L : ℕ} (rel : ℕ → Set (MvPolynomial (Fin L) F)) (v : ℕ) : Set ((Fin L → F) → F) :=
  {g | ∃ u < v, ∃ p ∈ rel u, g = fun s => MvPolynomial.eval s p}

/-- Round `v` is *old* if each of its values is a fixed linear combination of values released before, whatever the
state. Anyone then computes its release ahead of time. -/
def Old {F : Type} [Field F] {L : ℕ} (rel : ℕ → Set (MvPolynomial (Fin L) F)) (v : ℕ) : Prop :=
  ∀ p ∈ rel v, (fun s => MvPolynomial.eval s p) ∈ Submodule.span F (released rel v)

/-- **Low degree.** Let all states together be `L` elements of a field, and let each round release public
polynomials of degree at most `D` in them. Then at most `C(L + D, D)` rounds are not old. The count grows like `L^D`,
so it bites only at small degree. -/
def ClaimLowDegree : Prop :=
  ∀ (F : Type) [Field F] (L D : ℕ) (rel : ℕ → Set (MvPolynomial (Fin L) F)),
    (∀ v, ∀ p ∈ rel v, p.totalDegree ≤ D) → ∀ m, ((range m).filter fun v => ¬ Old rel v).card ≤ (L + D).choose D

/-! ## Pins -/

/-- A sharing of a value among `N` parties: a world fixes public data, each party's share and the value. A combiner
reads the public data and the shares of a set of parties, and returns a value or refuses. -/
structure Sharing (N : ℕ) (World Pub Share Val : Type) where
  pub : World → Pub
  share : World → Fin N → Share
  val : World → Val
  comb : Pub → Finset (Fin N) → (Fin N → Share) → Option Val
  /-- The combiner reads only the shares of the set. -/
  reads : ∀ p S x y, (∀ i ∈ S, x i = y i) → comb p S x = comb p S y

namespace Sharing
variable {N : ℕ} {World Pub Share Val : Type} (X : Sharing N World Pub Share Val)
/-- The true shares of any quorum give the value. -/
def Correct (q : ℕ) : Prop := ∀ w S, S.card = q → X.comb (X.pub w) S (X.share w) = some (X.val w)
/-- If at most `f` shares of a quorum are false and the combiner returns a value, it is the true value. This is
perfect: it ranges over all false shares. -/
def Unique (q f : ℕ) : Prop :=
  ∀ w S F x y, S.card = q → F.card ≤ f → (∀ i ∈ S \ F, x i = X.share w i) → X.comb (X.pub w) S x = some y → y = X.val w
/-- The public data and the shares of any `r` parties fix the value. -/
def Fixed (r : ℕ) : Prop :=
  ∀ w w' (A : Finset (Fin N)), A.card = r → X.pub w = X.pub w' → (∀ i ∈ A, X.share w i = X.share w' i) →
    X.val w = X.val w'
end Sharing

/-- **Pins.** In a correct sharing with a perfectly unique value, public data and `q - f` shares fix the value. At
`N = 3f + 1` and `q = 2f + 1` these are the `f` corrupt shares and one honest share. A later release point has two
doors. Public data may fix the value together with `q - f` shares, and hide it only from bounded attackers. Or it may
hide the value and bind only them. -/
def ClaimPins : Prop :=
  ∀ (N q f : ℕ) (World Pub Share Val : Type) (X : Sharing N World Pub Share Val), f ≤ q → q ≤ N →
    X.Correct q → X.Unique q f → X.Fixed (q - f)

/-- **Votes judged alone.** Let a public check judge each share alone, let true shares pass, and let any `q` shares
that pass give the value. Let the value move with each share, as it does at degree `q - 1`. Then the check binds each
share: only the true one passes. The first two premises already make the public data alone fix the value, as the
public key shares of BLS do. A check that binds only bounded attackers lies outside. -/
def ClaimAlone : Prop :=
  ∀ (N q : ℕ) (World Pub Share Val : Type) (X : Sharing N World Pub Share Val) (check : Pub → Fin N → Share → Prop),
    1 ≤ q → q ≤ N → (∀ w i, check (X.pub w) i (X.share w i)) →
    (∀ w S x, S.card = q → (∀ i ∈ S, check (X.pub w) i (x i)) → X.comb (X.pub w) S x = some (X.val w)) →
    (∀ p S x i a b v, S.card = q → i ∈ S → X.comb p S (Function.update x i a) = some v →
      X.comb p S (Function.update x i b) = some v → a = b) →
    ∀ w i a, check (X.pub w) i a → a = X.share w i

/-! ## A late vote -/

/-- Linear sharing. All coins form a vector of `W`, and every value is a linear function of it. `pub` is the space of
public values, `known i` what party `i` knows, `vote i` the values in its vote, and `seed` the seed. -/
structure Linear (N : ℕ) (K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  pub : Submodule K (Dual K W)
  known : Fin N → Submodule K (Dual K W)
  vote : Fin N → Submodule K (Dual K W)
  vote_le : ∀ i, vote i ≤ known i
  seed : Dual K W

namespace Linear
variable {N : ℕ} {K W : Type} [Field K] [AddCommGroup W] [Module K W] (X : Linear N K W)
/-- The seed stays hidden from `f` corrupt parties until `q - f` others have voted. -/
def Hides (q f : ℕ) : Prop :=
  ∀ C R : Finset (Fin N), C.card ≤ f → R.card ≤ q - f - 1 →
    X.seed ∉ X.pub ⊔ (⨆ i ∈ C, X.known i) ⊔ ⨆ i ∈ R, X.vote i
/-- The *pins* for the vote of party `j` are values whose hashes are public. The vote is judged alone, on arrival, so
the verifier recomputes each from public data and this vote, and some party other than `j` knew it when it made the hash, since `j` slept. -/
def Pins (j : Fin N) (pins : Set (Dual K W)) : Prop :=
  ∀ p ∈ pins, p ∈ X.pub ⊔ X.vote j ∧ ∃ i ≠ j, p ∈ X.known i
/-- Any `q - 1` other votes and the vote of `j` open the seed, and the opening is *sound*: a corrupt `j` may shift
its vote by any `d` that keeps the public values and the pins, and this must not move its part `c` of the seed. -/
def OpensSoundly (q : ℕ) (j : Fin N) (pins : Set (Dual K W)) : Prop :=
  ∀ T : Finset (Fin N), j ∉ T → T.card = q - 1 → ∃ a ∈ X.pub, ∃ b ∈ ⨆ i ∈ T, X.vote i, ∃ c ∈ X.vote j,
    X.seed = a + b + c ∧ ∀ d : W, (∀ p ∈ X.pub, p d = 0) → (∀ p ∈ pins, p d = 0) → c d = 0
end Linear

/-- **Makers.** No `f` parties other than `j` know all pins for the vote of `j`, even with public values. -/
def ClaimMakers : Prop :=
  ∀ (N q f : ℕ) (K W : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Linear N K W)
    (j : Fin N) (pins : Set (Dual K W)), f < q → q ≤ N → X.Hides q f → X.OpensSoundly q j pins →
    ∀ M : Finset (Fin N), j ∉ M → M.card ≤ f → ¬ ∀ p ∈ pins, p ∈ X.pub ⊔ ⨆ i ∈ M, X.known i

/-- **A late vote.** The vote of a party that made no pin holds at least `f + 1` independent values of `K`, the field
of the seed. Bytes follow only if `K` is large. It must be if each hash covers one value and hides it, but one hash
over several values of a small field stays in the class. -/
def ClaimLateVote : Prop :=
  ∀ (N q f : ℕ) (K W : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Linear N K W)
    (j : Fin N) (pins : Set (Dual K W)), f < q → q ≤ N → X.Hides q f → X.Pins j pins → X.OpensSoundly q j pins →
    f + 1 ≤ finrank K (X.vote j)

/-! ## Release -/

/-- A seed that opens from votes. A world fixes public data, each party's secret, the *field* that each vote carries,
and the value. The parties of `C` are corrupt, and those of `U` were left out. -/
structure Opening (N q : ℕ) (World Pub Sec Fld Val : Type) (C U : Finset (Fin N)) where
  pub : World → Pub
  sec : World → Fin N → Sec
  fld : World → Fin N → Fld
  val : World → Val
  opn : Pub → Finset (Fin N) → (Fin N → Fld) → Val
  own : Pub → Fin N → Sec → Fld
  late : Pub → (C → Sec) → Fin N → Fld
  /-- Public data and the fields in any `q` votes open the value. -/
  opens : ∀ w S x, S.card = q → (∀ i ∈ S, x i = fld w i) → opn (pub w) S x = val w
  /-- A party's field follows from its secret. -/
  owns : ∀ w i, fld w i = own (pub w) i (sec w i)
  /-- The fields of `U` follow from public data and the secrets of `C`. -/
  lates : ∀ w, ∀ i ∈ U, fld w i = late (pub w) (fun c => sec w c) i

/-- The value opens from public data, the secrets of `C` and the fields of `R`, given as any `x` that is true on `R`. -/
def Opening.From {N q : ℕ} {World Pub Sec Fld Val : Type} {C U : Finset (Fin N)}
    (X : Opening N q World Pub Sec Fld Val C U) (R : Finset (Fin N)) : Prop :=
  ∀ w (x : Fin N → Fld), (∀ i ∈ R, x i = X.fld w i) → X.opn (X.pub w) (C ∪ U ∪ R) (fun i =>
    if i ∈ C then X.own (X.pub w) i (X.sec w i) else if i ∈ U then X.late (X.pub w) (fun c => X.sec w c) i else x i) = X.val w

/-- **Release.** The value opens from the fields of any `q - |C| - |U|` other parties `R`. At `N = 3f + 1` and
`q = 2f + 1`, with `f` corrupt and `f` left out, the field of any one other party opens it. With nobody left out
the count is `f + 1`. The opening is efficient if `opn`, `own` and `late` are. -/
def ClaimRelease : Prop :=
  (∀ (N q : ℕ) (World Pub Sec Fld Val : Type) (C U R : Finset (Fin N)) (X : Opening N q World Pub Sec Fld Val C U),
    Disjoint C U → Disjoint (C ∪ U) R → C.card + U.card + R.card = q → X.From R) ∧
  ∀ (f : ℕ) (World Pub Sec Fld Val : Type) (C U : Finset (Fin (3 * f + 1)))
    (X : Opening (3 * f + 1) (2 * f + 1) World Pub Sec Fld Val C U),
    Disjoint C U → C.card = f → U.card = f → ∀ r ∉ C ∪ U, X.From {r}

end LowerBounds.Seeds
