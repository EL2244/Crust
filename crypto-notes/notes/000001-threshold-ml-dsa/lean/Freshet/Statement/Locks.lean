import Mathlib
import QuorumLock.Statement.Span
/-! # Freshet: the algebra of Lemmas 1 to 3

Each view has four polynomials in two variables, `Φ₀, Φ₁, Φ₂` and `Ψ`, of degree below `T = N - f` in the first variable
and at most `f` in the second. They are *dealt*: each of `T` base parties `b` picks its row `r_b(Y)`, a polynomial of
degree at most `f`, and the polynomial is the one whose row at each base party's point is that party's row,
`Φ(X, Y) = ∑_b L_b(X) r_b(Y)` with the Lagrange basis `L_b` of the base points. Party `l` gets `r_b(x_l)` from each
base party, so it holds the column `Φ(X, x_l)`, and a party outside the base gets its row from the columns of others.

A block's digest gives two multipliers `α₁, α₂`, and the first lock uses `Φ = Φ₀ + α₁ Φ₁ + α₂ Φ₂`. A notarize vote of
party `i` shows its row `Φ(x_i, Y)`. At `D = T - g` honest rows for one digest, with the `g` corrupt ones, the values
`Φ(0, Y)` follow, and their hash is the salt. The second lock `Ψ` has no multiplier. A finalize vote shows the row
`Ψ(x_i, Y)` and hides the party's share of the response under a hash of `Ψ(0, x_i)`.

This file states what the design's Lemmas 1 to 3 say about these polynomials, with no game. The claims take each base
dealer's points as the values of one row of degree at most `f`, the type `Fin (f + 1) → F` of a row; the test of degree
in the dealing gives that (`Freshet.Dealing`, `RowsConsistent`). The rushing form of `DealtLaw`, where
corrupt base parties fix their rows after they see their columns, is not stated here. The proof of Lemma 1 in proofs/freshet.md covers it, since it conditions on the view before any vote.
* **Lemma 1.** The dealt polynomial has the chosen rows at the base. A row that fits `2f + 1` senders, at most `f` of
  them corrupt, is the true row. Given the rows and the columns at the corrupt parties, which is all that they learn of a
  deal, the dealt polynomial is uniform among those with these rows and columns (`DealtLaw`), and these differ by
  `Z(X) Z(Y) φ(X, Y)`, where `Z` vanishes at the corrupt points and `φ` has `T - g` by `f + 1 - g` coefficients
  (`Fibre`). This is the ideal form of `QuorumLock.Statement.Hiding` with `N - f` for `T`.
* **Lemma 2.** With each honest party voting at most once a view, one digest at most gets `D` honest votes (`OneFull`);
  since each honest party holds one table, all full digests have one `tab` (`OneTable`), and as a table's nonce numbers
  rise no nonce serves two views (`OneNonce`); and a certificate with `T` listed parties whose checks pass fixes `Φ(0, Y)`
  (`CertifiedSalt`).
* **Lemma 3.** Let a digest get fewer than `D` honest rows, and others at most `D` (a digest that becomes full leaves at
  most `f` elsewhere), each on a digest whose multipliers differ from its own. Then the rows shown leave its key `Φ(0, Y)` undetermined (`KeyHidden`). With no multiplier, the
  same holds for rows on one digest alone, which is the case of `Ψ`.

The probability in Lemma 3, that no call of the hash holds an undetermined element at its true value, is in
the claims on the views game (`Statement.Claims`, `lockLoss`), where the calls are made. -/
open Finset
open scoped BigOperators
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-! ## Polynomials -/
/-- The value at `y` of a polynomial of degree at most `f` given by its coefficients. -/
def evalRow {f : ℕ} (r : Fin (f + 1) → F) (y : F) : F := ∑ τ, r τ * y ^ (τ : ℕ)
/-- The Lagrange basis polynomial of the base party `b` at `a`: 1 at `x_b` and 0 at the other base points. -/
def lag (x : Party → F) (base : Finset Party) (b : Party) (a : F) : F :=
  ∏ d ∈ base.erase b, (a - x d) / (x b - x d)
/-- The dealt polynomial, as a function of two variables: `Φ(a, y) = ∑_b L_b(a) r_b(y)` over the base. -/
def dealt {f : ℕ} (x : Party → F) (base : Finset Party) (rows : Party → Fin (f + 1) → F) (a y : F) : F :=
  ∑ b ∈ base, lag x base b a * evalRow (rows b) y
/-- The polynomial that vanishes at the corrupt points. -/
def Z (x : Party → F) (C : Finset Party) (a : F) : F := ∏ c ∈ C, (a - x c)
/-- `Z(a) Z(y) φ(a, y)` for `φ` with `m` by `n` coefficients. -/
def shift {m n : ℕ} (x : Party → F) (C : Finset Party) (φ : Fin m → Fin n → F) (a y : F) : F :=
  Z x C a * Z x C y * ∑ l, ∑ τ, φ l τ * a ^ (l : ℕ) * y ^ (τ : ℕ)
/-- The rows and the columns of a polynomial at the corrupt parties. -/
def atCorrupt (x : Party → F) (C : Finset Party) (Φ : F → F → F) : C → (F → F) × (F → F) :=
  fun c => (fun y => Φ (x c) y, fun a => Φ a (x c))

/-- The sizes of a deal: `N ≥ 3f + 1` parties at distinct nonzero points, at most `f` of them corrupt, and a base of
`T = N - f` parties. -/
structure Sizes (x : Party → F) (f : ℕ) (C base : Finset Party) : Prop where
  inj : Function.Injective x
  ne : ∀ i, x i ≠ 0
  parties : 3 * f + 1 ≤ Fintype.card Party
  corrupt : C.card ≤ f
  base : base.card = Fintype.card Party - f

/-! ## Lemma 1: dealt locks -/
/-- The distribution of the dealt polynomial: the rows of the corrupt base parties are `ρ`, and those of the honest base parties are
uniform. -/
noncomputable def dealLaw {f : ℕ} (x : Party → F) (C base : Finset Party) (ρ : Party → Fin (f + 1) → F) :
    PMF (F → F → F) :=
  (PMF.uniformOfFintype (Party → Fin (f + 1) → F)).map fun h =>
    dealt x base (fun b => if b ∈ C then ρ b else h b)

/-- **The base rows stand.** The row of the dealt polynomial at a base party is that party's row. -/
def RowsAtBase : Prop := ∀ (x : Party → F) (f : ℕ) (C base : Finset Party), Sizes x f C base →
  ∀ (rows : Party → Fin (f + 1) → F), ∀ b ∈ base, ∀ y, dealt x base rows (x b) y = evalRow (rows b) y

/-- **A row from `2f + 1` senders is true.** A party `j` gets from each sender `l` of a set `S` of `2f + 1` a value, which
is `Φ(x_j, x_l)` if `l` is honest. A polynomial of degree at most `f` that fits all these values is `Φ(x_j, Y)`. -/
def RowDecodes : Prop := ∀ (x : Party → F) (f : ℕ) (C base : Finset Party), Sizes x f C base →
  ∀ (rows : Party → Fin (f + 1) → F) (j : Party) (S : Finset Party) (v : Party → F) (p : Fin (f + 1) → F),
    2 * f + 1 ≤ S.card → (∀ l ∈ S, l ∉ C → v l = dealt x base rows (x j) (x l)) →
    (∀ l ∈ S, evalRow p (x l) = v l) → ∀ y, evalRow p y = dealt x base rows (x j) y

/-- **The distribution given the corrupt parties' view.** Two polynomials of the dealt shape with the same rows and columns at the
corrupt parties are equally likely to be dealt, whatever the corrupt base parties chose. -/
def DealtLaw : Prop := ∀ (x : Party → F) (f : ℕ) (C base : Finset Party), Sizes x f C base →
  ∀ (ρ rows₀ rows₁ : Party → Fin (f + 1) → F),
    atCorrupt x C (dealt x base rows₀) = atCorrupt x C (dealt x base rows₁) →
    dealLaw x C base ρ (dealt x base rows₀) = dealLaw x C base ρ (dealt x base rows₁)

/-- **The fibres.** Dealt polynomials with the same rows and columns at the corrupt parties are those that differ by
`Z(X) Z(Y) φ(X, Y)`, with `φ` of `T - g` by `f + 1 - g` coefficients, and each such difference is reached. -/
def Fibre : Prop := ∀ (x : Party → F) (f : ℕ) (C base : Finset Party), Sizes x f C base →
  ∀ (rows : Party → Fin (f + 1) → F),
    (∀ rows' : Party → Fin (f + 1) → F, atCorrupt x C (dealt x base rows') = atCorrupt x C (dealt x base rows) →
      ∃ φ : Fin (base.card - C.card) → Fin (f + 1 - C.card) → F,
        dealt x base rows' = fun a y => dealt x base rows a y + shift x C φ a y) ∧
    (∀ φ : Fin (base.card - C.card) → Fin (f + 1 - C.card) → F, ∃ rows' : Party → Fin (f + 1) → F,
        dealt x base rows' = fun a y => dealt x base rows a y + shift x C φ a y)

/-! ## Lemma 2: one salt -/
/-- A digest is *full* once `D = N - f - g` honest parties have voted for it. Each honest party votes at most once a view. -/
def Full {G : Type} [DecidableEq G] (C : Finset Party) (f : ℕ) (vote : Party → Option G) (d : G) : Prop :=
  Fintype.card Party - f - C.card ≤ (univ.filter fun i => i ∉ C ∧ vote i = some d).card

/-- **One full digest a view.** -/
def OneFull : Prop := ∀ (G : Type) [DecidableEq G] (f : ℕ) (C : Finset Party), 3 * f + 1 ≤ Fintype.card Party → C.card ≤ f →
  ∀ (vote : Party → Option G) (d d' : G), Full C f vote d → Full C f vote d' → d = d'

/-- **A certificate fixes the salt's input.** A certificate lists `T = N - f` distinct parties, at most `f` of them
corrupt, and a polynomial `φ` of degree at most `f`. If `φ(x_i)` is the true `Φ(0, x_i)` at each honest listed party,
which the checks in its vote bind unless the hash collides, then `φ` is the true `Φ(0, Y)`. -/
def CertifiedSalt : Prop := ∀ (x : Party → F) (f : ℕ) (C : Finset Party) (listed : Finset Party),
  Function.Injective x → 3 * f + 1 ≤ Fintype.card Party → (listed ∩ C).card ≤ f →
  listed.card = Fintype.card Party - f → ∀ (φ φt : Fin (f + 1) → F),
    (∀ i ∈ listed, i ∉ C → evalRow φ (x i) = evalRow φt (x i)) → φ = φt

/-- **One table for all full digests.** Let each honest party hold one table, and let two digests each have `N - f - g`
honest voters, the voters of each holding one table. Then the two tables are equal. -/
def OneTable : Prop := ∀ (T : Type) (f : ℕ) (C : Finset Party) (tab : Party → T) (S S' : Finset Party) (t t' : T),
  3 * f + 1 ≤ Fintype.card Party → C.card ≤ f → (∀ i ∈ S, i ∉ C) → (∀ i ∈ S', i ∉ C) →
  Fintype.card Party - f - C.card ≤ S.card → Fintype.card Party - f - C.card ≤ S'.card →
  (∀ i ∈ S, tab i = t) → (∀ i ∈ S', tab i = t') → t = t'

/-- **No nonce for two views.** In a table whose nonce numbers rise with the views, two views with one nonce are one. -/
def OneNonce : Prop := ∀ (L : ℕ) (num : Fin L → Option ℕ),
  (∀ a b : Fin L, a < b → ∀ x y, num a = some x → num b = some y → x < y) →
  ∀ a b : Fin L, ∀ x, num a = some x → num b = some x → a = b

/-! ## Lemma 3: both locks hide -/
open QuorumLock in
/-- **The key of a digest stays undetermined.** After the rows and columns of the corrupt parties are taken out, an
honest row at `x` for a digest with multipliers `α` shows the functional `(1, α) ⊗ (1, x, …, x^(D-1))` of the free
coefficients, and the key reads `(1, α_t) ⊗ (1, 0, …, 0)`. Let the honest voters be at distinct nonzero points. Let the
digest `t` have fewer than `D` honest rows, and the others at most `D` in all, each on a digest whose multipliers differ
from those of `t`. Then the key of `t` is not in the span of what the rows show. -/
def KeyHidden : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [DecidableEq G] (K D : ℕ) (x : ι → F) (H : G → Fin K → F)
    (vote : ι → Option G) (t : G),
    Function.Injective x → (∀ i, x i ≠ 0) →
    (univ.filter fun i => vote i = some t).card < D →
    (univ.filter fun i => vote i ≠ none ∧ vote i ≠ some t).card ≤ D →
    (∀ i g, vote i = some g → g ≠ t → H g ≠ H t) →
    tensor (D := D) (mult (H t)) 0 ∉
      Submodule.span F {v | ∃ i g, vote i = some g ∧ v = tensor (D := D) (mult (H g)) (x i)}

end Freshet.Locks
