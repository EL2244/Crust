import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Power

/-!
# The packed engine's last check: truth and privacy

Lemmas under Theorem 2 of "Nunatak on oblivious transfer: protocol and proof" (section 2, the
engine): steps of its parts (1), (2) and (4) that are about Reed–Solomon codes and random weights
alone.

*The code.* `Packing` holds `M` columns and `K` secret points, all distinct. A row is a polynomial of
degree below `K + P`, and a product of two rows has degree below `d = 2(K + P) - 1`; put
`D = M + 1 - d`. A run shows at most `P = P' + 128` columns of each honest row: the `P'` columns that
the coin opens and at most 128 tested ones (`Shown`, `ShownFits`; that no more are tested is part
(3)).

*Truth.* Two different words of degree below `d` differ on at least `D` columns (`Distance`). The last
check compares each claimed word with what the opened symbols give, so the step that needs care is
from a false claim to `D` flagged columns, in the two cases of part (1).

In the near case the committed symbols lie within `D` columns of their decoded rows. Call a column
bad if a committed symbol leaves its decoded row there. On every other column the opened symbols
give the true value, so the bad columns and the columns flagged by a false claim's own check number
together at least `D` (`FlaggedTruth`, first part). The proximity test flags the bad columns under two
conditions. First, the proximity row is the true one, which combines the decoded rows; a false one
differs from the combined symbols on at least `D` columns of its own, since `2D` is under the row
code's distance (`FlaggedTruth`, third part). Second, the test's weights cancel no column's errors.
The true row is flagged exactly where the combined symbol leaves it. That is never on a column that
is not bad, and it is on every bad column but for a share of at most `|bad|/|E|` of the weights, which
lie in a field `E` (`TrueFlags`; `weightsCancel` in the witnesses shows such weights). This share fits
inside the chance `M/|F|^9` of part (1): a signer's rows are near or far, so only one of the two
chances arises. Under both conditions every column that is not flagged gives the true value, so each
column where the claim is false is flagged by the claim's own check or by the proximity test, and
the flagged columns number at least `D` (`TrueFlags`, third part).

In the far case the combined symbols lie at least `D` columns from every word of the row code, and
the proximity test's row, which is such a word, is flagged wherever it leaves them (`FlaggedTruth`,
second part). In each case a uniform set of `P'` distinct columns misses every flagged column with
chance at most `(1 - D/M)^P'` (`CoinMisses`); `Misses` is the same bound when both words have degree
below `d`.

The true value lies in the product code: each opened sum `O = U V + φx V + φy U + R`, with the public
rows `φx, φy` and the three-part mask `R` of proofs/nunatak-ot.md, has degree below `d` (`TrueDegree`). At the example of that file (`M = 25,000`, `K = 10,311`,
`P' = 980`) `D = 2,164` is under half the row code's distance
`13,582`, and the chance is at most `2^-128` (`DesignMisses`, `DesignTruth`). The transform's sizes in that file are `M = 24,576`, `K = 7,845`, `P' = 219`;
there `D = 8,194` is not under half the row
code's distance `16,385`, while `8,192` is and still gives `2^-128` (`CrateSizes`).

*Privacy.* All pairs of secrets and values at `P` or fewer columns come from equally many rows
(`Uniform`), so a row's shown values are uniform and independent of its secrets (`Hides`). That is
hiding row by row, and it does not give the privacy of the opened sums `O`. Take `K = 1`, `P = 2`, the
secret point 0, one shown column and a mask `A + Z f` with one free row `f` of degree below
`K + P - 1 = 2`, under `Z = X^3 + z₂ X^2 + z₁ X`. The cheater takes the row `V = X^2 + z₂ X` as its
factor of the product `U V`. Each honest row is hidden row by row, since `U` and `A` are rows of the
code shown at one column and `f` is shown at one column of its two coefficients. Yet the whole
`O = U V + A + Z f`, with the shown values of `U` and `f`, fixes the secret of `U` (`oneFreeRowShows` in
the witnesses), while under the three-part mask at the same shape, with `V = X^2`, it does not
(`twoFreeRowsHide`).

The mask of proofs/nunatak-ot.md is `R = R₀ + Z (R₁ + X^(P-1) R₂)`, with `Z` vanishing at the `K` secret points alone
and two free rows `R₁, R₂`. In the mask pair, which masks every `O`, `R₀ = ∑ x^i row_i` over the 17
bit rows. Here `x` is a fixed element of `GF(2^17)` outside `GF(2)`, so that `1, x, …, x^16` are
independent over `GF(2)` (`powersIndependent` in the witnesses; with `x = 1` the secrets of `R₀` would
be bits, `oneGivesBits`). In the wide mask, which masks the product test alone, `R₀` is a third free
row.

For `P ≤ K + 1` (the condition `K ≥ P - 1` of that file) and rows that are zero on the shown columns, the free part
`Z (R₁ + X^(P-1) R₂)` reaches every word of degree below `d` that is zero on those columns and at the
secret points, and the whole mask every word of degree below `d` that is zero on those columns
(`MaskOnto`). So a sum under the wide mask, with the shown columns of its mask rows, depends on the
rest of the sum only through the rest's values at the shown columns; under the free part alone it
depends on the rest also through the rest's values at the secret points (`MaskHides`). For `O` the
secrets of `R₀` mask those values, which is `maskCoset` in `PackedAdder`.

*The tests of step 8.* Both tests take their weights in an extension `E` of degree 9, and their
claims are read over `E`, to which the columns, the secret points and `Z` lift (`liftPacking` in the
witnesses). Each proximity test row is shown with a mask row of its own, a random word of the same
code; the shown row is then uniform, and with the mask's opened columns it depends on the test row
only through the test row's values at those columns (`MaskedTest`).

The bit test's row is a weighted sum of `row^2 - row` over the bit rows, a word of degree below `d`,
and the test checks that it is zero at the secret points. It is zero there when the secrets are bits.
When some secret is not a bit, it is zero at all of them for a share of at most `1/|E|` of the weights
(`BitRow`). The proximity test's mask cannot serve here: a uniform mask word makes the shown word's
values at the secret points uniform, so the test would check nothing (`wordMaskEmptiesBitTest` in the
witnesses). The bit test's row is shown instead with the free part `Z (R₁ + X^(P-1) R₂)` of two free
rows of its own. The shown word stays in the product code, keeps the row's values at the secret
points, and with the shown columns of `R₁, R₂` depends on the row only through its values at the
shown columns and at the secret points (`BitMask`). These mask rows are rows of the code, so part (1)
decodes them with the others.

A mask committed as one word that is zero at the secret points would need a proximity gap for that
smaller code. Its distance is at least `M + 1 - d + K` (`SubcodeDistance`) and no more
(`subcodeAttained` in the witnesses), which is `16,039` at the transform's sizes, under `2 · 8,192`. The
largest `D` under half of it is `8,019`, and `(1 - 8019/24576)^219` lies between `2^-128` and `2^-124`
(`SubcodeSizes`).

What a reader must accept as modelling: the coin is ideal and drawn after the flagged columns and the
claimed words are fixed (the coin of proofs/nunatak-ot.md hashes a sum of committed pieces, and a cheater may stop
after seeing it, so the bound holds per batch); the tests' weights are uniform, one for each row, and
drawn after the symbols are committed; a mask row over `E` stands for the nine rows of the code that
make it; the shown columns are fixed before the honest rows are drawn; one product and one signer's
proximity test at a time, with one honest signer.

Not in Lean: extraction by proximity gaps (part (1), which gives the two cases and the decoded rows,
except with chance `M/|F|^9`); the tested positions of a cheating sender or receiver (part (3)); for
part (4), hiding of unopened columns by the hash tree, the parity rows and the outputs, several honest signers
at once, the rows over the integers modulo q and the key share; the tie (part (5)); the key
(part (6)); and how these lemmas make the engine realize its ideal preprocessing (part (7)).
-/

namespace Packed

open Polynomial Finset

/-- `M` columns at distinct points. -/
structure Columns (F : Type*) [Field F] (M : ℕ) where
  pt : Fin M → F
  pt_inj : Function.Injective pt

/-- The columns on which two words, given as polynomials, differ. -/
def diff {F : Type*} [Field F] [DecidableEq F] {M : ℕ} (cols : Columns F M) (g h : F[X]) :
    Finset (Fin M) :=
  univ.filter fun i => g.eval (cols.pt i) ≠ h.eval (cols.pt i)

/-- The values of a word at the columns `J`; other entries are zero. -/
noncomputable def Columns.values {F : Type*} [Field F] {M : ℕ} (cols : Columns F M)
    (J : Finset (Fin M)) (w : F[X]) (j : Fin M) : F :=
  if j ∈ J then w.eval (cols.pt j) else 0

/-- The share of the sets of `P'` distinct columns, all equally likely, that miss every column of
`B`. -/
noncomputable def missShare (M P' : ℕ) (B : Finset (Fin M)) : ℝ :=
  ((((univ : Finset (Fin M)).powersetCard P').filter (fun J => Disjoint J B)).card : ℝ)
    / (((univ : Finset (Fin M)).powersetCard P').card : ℝ)

/-- **Distance.** Two different polynomials of degree below `d` differ on at least `M + 1 - d` of
`M` columns. -/
def Distance : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (M : ℕ) (cols : Columns F M) (d : ℕ) (g h : F[X]),
    g.degree < d → h.degree < d → g ≠ h → M + 1 ≤ (diff cols g h).card + d

/-- **The coin misses.** If the claimed word `g` and the true word `h`, both of degree below `d`,
differ, then among the sets of `P'` distinct columns, all equally likely, the share of these sets on
every column of which they agree is at most `(1 - D/M)^P'`, where `D = M + 1 - d`. -/
def Misses : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (M : ℕ) (cols : Columns F M) (d P' : ℕ) (g h : F[X]),
    0 < M → P' ≤ M → d ≤ M + 1 → g.degree < d → h.degree < d → g ≠ h →
      ((((univ : Finset (Fin M)).powersetCard P').filter
          (fun J => ∀ i ∈ J, g.eval (cols.pt i) = h.eval (cols.pt i))).card : ℝ)
        / (((univ : Finset (Fin M)).powersetCard P').card : ℝ)
      ≤ (1 - ((M + 1 - d : ℕ) : ℝ) / M) ^ P'

/-- **The example of proofs/nunatak-ot.md.** With `M = 25,000`, `K = 10,311`, `P = 980 + 128` and products of degree
below `2(K + P) - 1`, `D = M + 1 - d = 2,164`; that `D` is under half the distance
`M + 1 - (K + P) = 13,582` of the row code, which part (1) needs; and `(1 - D/M)^980 ≤ 2^-128`. -/
def DesignMisses : Prop :=
  25000 + 1 - (2 * (10311 + (980 + 128)) - 1) = 2164 ∧
    2 * 2164 < 25000 + 1 - (10311 + (980 + 128)) ∧
    (1 - (2164 : ℝ) / 25000) ^ 980 ≤ (2 : ℝ) ^ (-(128 : ℤ))

/-- **The coin misses flagged columns.** For any set of at least `D` flagged columns, fixed before the
coin, the share of the sets of `P' ≤ M` distinct columns, all equally likely, that miss every flagged
column is at most `(1 - D/M)^P'`. -/
def CoinMisses : Prop :=
  ∀ (M D P' : ℕ) (flagged : Finset (Fin M)), 0 < M → P' ≤ M → D ≤ flagged.card →
    missShare M P' flagged ≤ (1 - (D : ℝ) / M) ^ P'

/-- **From a false claim to flagged columns**, in the cases of part (1). The second and third parts
are read over the field of the proximity test's weights.

*Near case.* The committed rows decode; `bad` holds the columns where a committed symbol leaves its
decoded row, and on every other column the value `chk` that the check computes from the opened
symbols is the true value `h`. If the claim `g` differs from `h`, both of degree below `d`, the columns
of `bad` and the columns flagged by the claim's own check (`g ≠ chk`) number together at least
`D = M + 1 - d`, and a uniform set of `P'` distinct columns misses them all with chance at most
`(1 - D/M)^P'`. This part does not say that the proximity test flags the columns of `bad`. That needs
a true proximity row (the third part covers a false one) and weights that cancel no column's errors
(`TrueFlags`).

*Far case.* The combined symbols `w` lie at least `D` columns from every word of degree below `n` (the
row code's). The proximity test's row `g` is such a word, and its check flags each column where
`g ≠ w`; these number at least `D`, with the same bound on the coin.

*A false proximity row.* In the near case the combined symbols `w` lie within `D` columns of the true
proximity row `r`, which combines the decoded rows and has degree below `n`, and `2D` is under the row
code's distance `M + 1 - n`. The true row is flagged exactly where the combined symbol leaves it. A
false one `g ≠ r`, also of degree below `n`, is flagged on at least `D` columns, with the same bound on
the coin. -/
def FlaggedTruth : Prop :=
  (∀ (F : Type) [Field F] [DecidableEq F] (M : ℕ) (cols : Columns F M) (d P' : ℕ) (g h : F[X])
      (chk : Fin M → F) (bad : Finset (Fin M)),
      0 < M → P' ≤ M → g.degree < d → h.degree < d → g ≠ h →
      (∀ i ∉ bad, chk i = h.eval (cols.pt i)) →
        M + 1 - d ≤ (bad ∪ univ.filter fun i => g.eval (cols.pt i) ≠ chk i).card ∧
        missShare M P' (bad ∪ univ.filter fun i => g.eval (cols.pt i) ≠ chk i)
          ≤ (1 - ((M + 1 - d : ℕ) : ℝ) / M) ^ P') ∧
  (∀ (F : Type) [Field F] [DecidableEq F] (M : ℕ) (cols : Columns F M) (n D P' : ℕ) (g : F[X])
      (w : Fin M → F), 0 < M → P' ≤ M → g.degree < n →
      (∀ r : F[X], r.degree < n → D ≤ (univ.filter fun i => r.eval (cols.pt i) ≠ w i).card) →
        D ≤ (univ.filter fun i => g.eval (cols.pt i) ≠ w i).card ∧
        missShare M P' (univ.filter fun i => g.eval (cols.pt i) ≠ w i) ≤ (1 - (D : ℝ) / M) ^ P') ∧
  (∀ (F : Type) [Field F] [DecidableEq F] (M : ℕ) (cols : Columns F M) (n D P' : ℕ) (g r : F[X])
      (w : Fin M → F), 0 < M → P' ≤ M → g.degree < n → r.degree < n → g ≠ r →
      (univ.filter fun i => r.eval (cols.pt i) ≠ w i).card ≤ D → 2 * D < M + 1 - n →
        D ≤ (univ.filter fun i => g.eval (cols.pt i) ≠ w i).card ∧
        missShare M P' (univ.filter fun i => g.eval (cols.pt i) ≠ w i) ≤ (1 - (D : ℝ) / M) ^ P')

/-- One signer's rows in the near case: the symbols that it committed at the `M` columns and the rows
that they decode to, for `m` rows and for the proximity test's mask row. -/
structure Decoded (E : Type*) [Field E] (M m : ℕ) extends Columns E M where
  sym : Fin m → Fin M → E
  row : Fin m → E[X]
  maskSym : Fin M → E
  maskRow : E[X]

namespace Decoded

variable {E : Type*} [Field E] [DecidableEq E] {M m : ℕ} (δ : Decoded E M m)

/-- The bad columns, where a committed symbol leaves its decoded row. -/
noncomputable def bad : Finset (Fin M) :=
  univ.filter fun j =>
    δ.maskSym j ≠ δ.maskRow.eval (δ.pt j) ∨ ∃ i, δ.sym i j ≠ (δ.row i).eval (δ.pt j)

/-- The columns that the true proximity row flags under the weights `χ`. The true row is the decoded
mask row plus the weighted sum of the decoded rows, and the check compares it with the same sum of
the committed symbols. -/
noncomputable def flags (χ : Fin m → E) : Finset (Fin M) :=
  univ.filter fun j =>
    (δ.maskRow + ∑ i, C (χ i) * δ.row i).eval (δ.pt j) ≠ δ.maskSym j + ∑ i, χ i * δ.sym i j

end Decoded

open Classical in
/-- **What the true proximity row flags.** Take one signer's rows over the finite field `E` of the
weights. A share is taken among all vectors of weights, one weight for each row, all equally likely.

*Bad columns alone.* Under any weights the true proximity row flags no other column, so in the near
case the combined symbols lie within `D` columns of it.

*Every bad column.* The share of the weights under which it does not flag every bad column is at most
`|bad|/|E|`.

*With the near case.* Take false claims as in the first part of `FlaggedTruth`, over a field `F` and
chosen after the weights. The share of the weights under which some such claim leaves fewer than
`D = M + 1 - d` columns flagged, by the true proximity row or by the claim's own check, is at most
`|bad|/|E|` as well.

With several signers, `bad` in `FlaggedTruth` is the union of their bad columns, and the shares add. -/
def TrueFlags : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] (M m : ℕ) (δ : Decoded E M m),
    (∀ χ : Fin m → E, δ.flags χ ⊆ δ.bad) ∧
    ((univ.filter fun χ : Fin m → E => δ.flags χ ≠ δ.bad).card : ℝ) / (Fintype.card E : ℝ) ^ m
      ≤ (δ.bad.card : ℝ) / (Fintype.card E : ℝ) ∧
    ∀ (F : Type) [Field F] [DecidableEq F] (cols : Columns F M) (d : ℕ), 0 < M →
      ((univ.filter fun χ : Fin m → E => ∃ (g h : F[X]) (chk : Fin M → F),
          g.degree < d ∧ h.degree < d ∧ g ≠ h ∧ (∀ j ∉ δ.bad, chk j = h.eval (cols.pt j)) ∧
          (δ.flags χ ∪ univ.filter fun j => g.eval (cols.pt j) ≠ chk j).card < M + 1 - d).card : ℝ)
          / (Fintype.card E : ℝ) ^ m
        ≤ (δ.bad.card : ℝ) / (Fintype.card E : ℝ)

/-- **The true value lies in the product code.** For `P ≥ 1`, rows `U, V` (the product's inputs),
public rows `φx, φy` (the packed public values `φ(x̂), φ(ŷ)` of proofs/nunatak-ot.md), the first part `R₀` of the
mask and the free rows `R₁, R₂`, all of degree below `K + P`, and `Z` of degree at most `K`, the opened
sum `O = U V + φx V + φy U + R₀ + Z (R₁ + X^(P-1) R₂)` has degree below `2(K + P) - 1`. At the example of that file this is `22,837`. -/
def TrueDegree : Prop :=
  ∀ (F : Type) [Field F] (K P : ℕ) (U V φx φy R₀ R₁ R₂ Z : F[X]), 0 < P →
    U.degree < (K + P : ℕ) → V.degree < (K + P : ℕ) → φx.degree < (K + P : ℕ) →
    φy.degree < (K + P : ℕ) → R₀.degree < (K + P : ℕ) → R₁.degree < (K + P : ℕ) →
    R₂.degree < (K + P : ℕ) → Z.natDegree ≤ K →
      (U * V + φx * V + φy * U + (R₀ + Z * (R₁ + X ^ (P - 1) * R₂))).degree
        < ((2 * (K + P) - 1 : ℕ) : WithBot ℕ)

/-- **The transform's sizes.** For the additive transform proofs/nunatak-ot.md takes `M = 24,576`, `K = 7,845` and
`P = 219 + 128`: the product code gives `D = 8,194`, whose bound is `2^-128`; that `D` is not under half
the distance `M + 1 - (K + P) = 16,385` of the row code, which part (1) needs; `8,192` is under half of
it; and `8,192` in place of `D` still gives `2^-128`. -/
def CrateSizes : Prop :=
  24576 + 1 - (2 * (7845 + (219 + 128)) - 1) = 8194 ∧
    (1 - (8194 : ℝ) / 24576) ^ 219 ≤ (2 : ℝ) ^ (-(128 : ℤ)) ∧
    24576 + 1 - (7845 + (219 + 128)) < 2 * 8194 ∧
    2 * 8192 < 24576 + 1 - (7845 + (219 + 128)) ∧
    (1 - (8192 : ℝ) / 24576) ^ 219 ≤ (2 : ℝ) ^ (-(128 : ℤ))

/-- Packed Reed–Solomon rows: the `M` columns and `K` secret points, all distinct (columns among
themselves, secret points among themselves, and no secret point at a column); rows have degree below
`K + P` and are given by their `K + P` coefficients. -/
structure Packing (F : Type*) [Field F] (K M P : ℕ) extends Columns F M where
  sec : Fin K → F
  sec_inj : Function.Injective sec
  apart : ∀ i j, sec i ≠ pt j

/-- The row with coefficients `c`: a polynomial of degree below `n`. -/
noncomputable def rowOf {F : Type*} [Field F] {n : ℕ} (c : Fin n → F) : F[X] :=
  ∑ m, C (c m) * X ^ (m : ℕ)

namespace Packing

variable {F : Type*} [Field F] {K M P : ℕ} (Pk : Packing F K M P)

/-- Its secrets: its values at the secret points. -/
noncomputable def secrets (c : Fin (K + P) → F) (i : Fin K) : F := (rowOf c).eval (Pk.sec i)

/-- Its values at the columns `J`; other entries are zero. -/
noncomputable def shown (J : Finset (Fin M)) (c : Fin (K + P) → F) : Fin M → F :=
  Pk.toColumns.values J (rowOf c)

/-- `Z`, the polynomial that vanishes at the `K` secret points: `∏ (X - sₖ)`. -/
noncomputable def zero : F[X] := ∏ k, (X - C (Pk.sec k))

/-- The three-part mask of proofs/nunatak-ot.md, `R₀ + Z (R₁ + X^(P-1) R₂)`. `R₀` is `∑ x^i row_i` in the mask pair and
a free row in the wide mask; `R₁` and `R₂` are free rows. -/
noncomputable def mask (R₀ R₁ R₂ : F[X]) : F[X] := R₀ + Pk.zero * (R₁ + X ^ (P - 1) * R₂)

end Packing

/-- The columns of each honest row that a run shows: the `P'` columns that the coin opens and the
tested ones, at most 128 of them (that no more are tested is part (3), not in Lean). Together they
number at most `P = P' + 128`. -/
structure Shown (M P' : ℕ) where
  opened : Finset (Fin M)
  tested : Finset (Fin M)
  opened_card : opened.card ≤ P'
  tested_card : tested.card ≤ 128

/-- All shown columns. -/
def Shown.cols {M P' : ℕ} (s : Shown M P') : Finset (Fin M) := s.opened ∪ s.tested

/-- **Truth at the example of proofs/nunatak-ot.md.** For packed rows with `M = 25,000` columns, `K = 10,311` secret
points and `P = 980 + 128`, if a claimed word and the true word, both of degree below
`2(K + P) - 1 = 22,837`, differ, the `980` columns of a uniform set of distinct columns all miss the
columns where they differ with chance at most `2^-128`. -/
def DesignTruth : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (Pk : Packing F 10311 25000 (980 + 128)) (g h : F[X]),
    g.degree < (2 * (10311 + (980 + 128)) - 1 : ℕ) →
    h.degree < (2 * (10311 + (980 + 128)) - 1 : ℕ) → g ≠ h →
      ((((univ : Finset (Fin 25000)).powersetCard 980).filter
          (fun J => ∀ i ∈ J, g.eval (Pk.pt i) = h.eval (Pk.pt i))).card : ℝ)
        / (((univ : Finset (Fin 25000)).powersetCard 980).card : ℝ)
      ≤ (2 : ℝ) ^ (-(128 : ℤ))

open Classical in
/-- **Privacy.** For any `P` or fewer columns `J`, any two vectors of secrets and any shown values,
as many rows have the first secrets and show these values at `J` as have the second. So a uniform
row, given its secrets, shows at `J` values whose law does not depend on the secrets. -/
def Hides : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (K M P : ℕ) (Pk : Packing F K M P) (J : Finset (Fin M)),
    J.card ≤ P → ∀ (σ σ' : Fin K → F) (v : Fin M → F),
      (univ.filter fun c => Pk.secrets c = σ ∧ Pk.shown J c = v).card
        = (univ.filter fun c => Pk.secrets c = σ' ∧ Pk.shown J c = v).card

open Classical in
/-- **The shown values are uniform.** For any `P` or fewer columns `J`, any two vectors of secrets
and any two sets of values on `J` (zero off `J`) come from equally many rows. So a uniform row's
values at `J` are uniform and independent of its secrets. -/
def Uniform : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (K M P : ℕ) (Pk : Packing F K M P) (J : Finset (Fin M)),
    J.card ≤ P → ∀ (σ σ' : Fin K → F) (v v' : Fin M → F), (∀ j ∉ J, v j = 0) → (∀ j ∉ J, v' j = 0) →
      (univ.filter fun c => Pk.secrets c = σ ∧ Pk.shown J c = v).card
        = (univ.filter fun c => Pk.secrets c = σ' ∧ Pk.shown J c = v').card

/-- **The mask of proofs/nunatak-ot.md reaches every word.** Let `P ≥ 1` and let `J` be any set of columns.

*Free part.* If `J` has at most `K + 1` columns, `Z (R₁ + X^(P-1) R₂)`, with free rows `R₁, R₂` of
degree below `K + P` that are zero on `J`, reaches every word of degree below `2(K + P) - 1` that is
zero on `J` and at the secret points.

*Whole mask.* If `J` has at most `P ≤ K + 1` columns, `R₀ + Z (R₁ + X^(P-1) R₂)`, with `R₀` also a row
of degree below `K + P` that is zero on `J`, reaches every word of degree below `2(K + P) - 1` that is
zero on `J`. -/
def MaskOnto : Prop :=
  ∀ (F : Type) [Field F] (K M P : ℕ) (Pk : Packing F K M P) (J : Finset (Fin M)), 0 < P →
    (J.card ≤ K + 1 → ∀ W : F[X], W.degree < (2 * (K + P) - 1 : ℕ) →
      (∀ j ∈ J, W.eval (Pk.pt j) = 0) → (∀ k, W.eval (Pk.sec k) = 0) →
      ∃ R₁ R₂ : F[X], R₁.degree < (K + P : ℕ) ∧ R₂.degree < (K + P : ℕ) ∧
        (∀ j ∈ J, R₁.eval (Pk.pt j) = 0 ∧ R₂.eval (Pk.pt j) = 0) ∧
        Pk.zero * (R₁ + X ^ (P - 1) * R₂) = W) ∧
    (J.card ≤ P → P ≤ K + 1 → ∀ W : F[X], W.degree < (2 * (K + P) - 1 : ℕ) →
      (∀ j ∈ J, W.eval (Pk.pt j) = 0) →
      ∃ R₀ R₁ R₂ : F[X], R₀.degree < (K + P : ℕ) ∧ R₁.degree < (K + P : ℕ) ∧
        R₂.degree < (K + P : ℕ) ∧
        (∀ j ∈ J, R₀.eval (Pk.pt j) = 0 ∧ R₁.eval (Pk.pt j) = 0 ∧ R₂.eval (Pk.pt j) = 0) ∧
        Pk.mask R₀ R₁ R₂ = W)

/-- **A run shows at most `P` columns.** The columns that a run shows of an honest row number at most
`P = P' + 128`, so `Hides`, `Uniform` and `MaskHides` apply to them. -/
def ShownFits : Prop := ∀ (M P' : ℕ) (s : Shown M P'), s.cols.card ≤ P' + 128

open Classical in
/-- **What a masked sum shows.** Take packed rows with `1 ≤ P ≤ K + 1` and at most `P` shown columns
`J` (`ShownFits`). Let `A` and `A'` be two values of the rest of a masked sum, of degree below
`2(K + P) - 1`, that agree at the shown columns.

*Wide mask*, the product test's. For every shown sum `W` and all values `v` shown at `J` of the three
free rows, as many masks give `A + R = W` with these shown values as give `A' + R = W`.

*Free part*, of the mask pair in each opened sum `O` (whose rest is the product, the public-times-row
terms and the mask pair's `R₀`) and the bit test's whole mask. If `A` and `A'` also agree at the secret
points, the same holds with the two free rows `R₁, R₂` alone.

So a masked sum and the shown columns of its mask rows have a law that depends on the rest only
through the rest's values at the shown columns, and under the free part also at the secret points.
For `O` the secrets of `R₀` mask those values, which is `maskCoset` in `PackedAdder`. -/
def MaskHides : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (K M P : ℕ) (Pk : Packing F K M P) (J : Finset (Fin M)),
    0 < P → J.card ≤ P → P ≤ K + 1 → ∀ A A' : F[X], A.degree < (2 * (K + P) - 1 : ℕ) →
      A'.degree < (2 * (K + P) - 1 : ℕ) → (∀ j ∈ J, A.eval (Pk.pt j) = A'.eval (Pk.pt j)) →
      (∀ (W : F[X]) (v : Fin 3 → Fin M → F),
        (univ.filter fun c : Fin 3 → Fin (K + P) → F =>
            A + Pk.mask (rowOf (c 0)) (rowOf (c 1)) (rowOf (c 2)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card
          = (univ.filter fun c : Fin 3 → Fin (K + P) → F =>
            A' + Pk.mask (rowOf (c 0)) (rowOf (c 1)) (rowOf (c 2)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card) ∧
      ((∀ k, A.eval (Pk.sec k) = A'.eval (Pk.sec k)) → ∀ (W : F[X]) (v : Fin 2 → Fin M → F),
        (univ.filter fun c : Fin 2 → Fin (K + P) → F =>
            A + Pk.zero * (rowOf (c 0) + X ^ (P - 1) * rowOf (c 1)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card
          = (univ.filter fun c : Fin 2 → Fin (K + P) → F =>
            A' + Pk.zero * (rowOf (c 0) + X ^ (P - 1) * rowOf (c 1)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card)

open Classical in
/-- **A masked proximity test row shows nothing.** Over any finite field `E` (the tests' weights lie
in an extension of degree 9), a proximity test row `T` of degree below `n` is shown as `T + ρ` for a
mask row `ρ`, a uniform word of degree below `n` whose columns `J` are opened with the rest. Every word
`W` of degree below `n` is shown by exactly one mask, whatever `T` is. For any two such test rows that agree
on `J`, each shown row and each set of opened values of the mask come from equally many masks, so
what is shown depends on the test row only through its values at `J`, which the opened columns of
the rows that it combines already give. This mask is for the proximity test alone; the bit test
has its own (`BitMask`). -/
def MaskedTest : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] (M n : ℕ) (cols : Columns E M) (T : E[X]), T.degree < n →
    (∀ W : E[X], W.degree < n → (univ.filter fun c : Fin n → E => T + rowOf c = W).card = 1) ∧
    ∀ (J : Finset (Fin M)) (T' : E[X]), T'.degree < n →
      (∀ j ∈ J, T.eval (cols.pt j) = T'.eval (cols.pt j)) → ∀ (W : E[X]) (v : Fin M → E),
        (univ.filter fun c : Fin n → E => T + rowOf c = W ∧ cols.values J (rowOf c) = v).card
          = (univ.filter fun c : Fin n → E => T' + rowOf c = W ∧ cols.values J (rowOf c) = v).card

/-- The bit test's row under the weights `χ`: the weighted sum of `row^2 - row` over the bit rows. -/
noncomputable def bitTestRow {E : Type*} [Field E] {m : ℕ} (row : Fin m → E[X]) (χ : Fin m → E) :
    E[X] :=
  ∑ i, C (χ i) * (row i ^ 2 - row i)

open Classical in
/-- **The bit test's row.** The claim is read over the field `E` of the weights, an extension of
degree 9.

*In the code.* For `P ≥ 1` and rows of degree below `K + P`, the row has degree below `2(K + P) - 1`.

*Honest rows pass.* If every secret of every row is 0 or 1, the row is zero at the secret points,
under any weights.

*Other rows rarely pass.* If some secret of some row is neither 0 nor 1, then among all vectors of
weights, one weight for each row and all equally likely, the share of those under which the row is
zero at every secret point is at most `1/|E|`. -/
def BitRow : Prop :=
  (∀ (E : Type) [Field E] (K P m : ℕ) (row : Fin m → E[X]) (χ : Fin m → E), 0 < P →
      (∀ i, (row i).degree < (K + P : ℕ)) →
      (bitTestRow row χ).degree < ((2 * (K + P) - 1 : ℕ) : WithBot ℕ)) ∧
  (∀ (E : Type) [Field E] (K M P m : ℕ) (Pk : Packing E K M P) (row : Fin m → E[X])
      (χ : Fin m → E), (∀ i k, (row i).eval (Pk.sec k) = 0 ∨ (row i).eval (Pk.sec k) = 1) →
      ∀ k, (bitTestRow row χ).eval (Pk.sec k) = 0) ∧
  ∀ (E : Type) [Field E] [Fintype E] (K M P m : ℕ) (Pk : Packing E K M P) (row : Fin m → E[X]),
    (∃ i k, (row i).eval (Pk.sec k) ≠ 0 ∧ (row i).eval (Pk.sec k) ≠ 1) →
      ((univ.filter fun χ : Fin m → E => ∀ k, (bitTestRow row χ).eval (Pk.sec k) = 0).card : ℝ)
          / (Fintype.card E : ℝ) ^ m
        ≤ 1 / (Fintype.card E : ℝ)

open Classical in
/-- **The bit test's mask.** The claim is read over the field of the weights, an extension of degree
9, where the test row and the mask rows lie. The bit test checks that its row `T`, a word of degree
below `2(K + P) - 1`, is zero at the secret points. It is shown as `T + Z (R₁ + X^(P-1) R₂)` with two
free rows `R₁, R₂` of degree below `K + P`, rows of the code committed with the others.

*In the code.* For `P ≥ 1` the shown word has degree below `2(K + P) - 1`.

*Keeps.* The shown word has `T`'s values at the secret points, so the test checks what it should.

*Hides.* Take `1 ≤ P ≤ K + 1` and at most `P` shown columns `J`. For two test rows `T, T'` of degree
below `2(K + P) - 1` that agree on `J` and at the secret points, each shown word and each set of
values of `R₁, R₂` at `J` come from equally many pairs `R₁, R₂`. So what is shown depends on `T` only
through its values at `J` and at the secret points, which are zero for an honest row (`BitRow`). This
part is the second part of `MaskHides`, stated again for the bit test. -/
def BitMask : Prop :=
  (∀ (F : Type) [Field F] (K M P : ℕ) (Pk : Packing F K M P) (T R₁ R₂ : F[X]), 0 < P →
      T.degree < (2 * (K + P) - 1 : ℕ) → R₁.degree < (K + P : ℕ) → R₂.degree < (K + P : ℕ) →
      (T + Pk.zero * (R₁ + X ^ (P - 1) * R₂)).degree
        < ((2 * (K + P) - 1 : ℕ) : WithBot ℕ)) ∧
  (∀ (F : Type) [Field F] (K M P : ℕ) (Pk : Packing F K M P) (T R₁ R₂ : F[X]) (k : Fin K),
      (T + Pk.zero * (R₁ + X ^ (P - 1) * R₂)).eval (Pk.sec k) = T.eval (Pk.sec k)) ∧
  ∀ (F : Type) [Field F] [Fintype F] (K M P : ℕ) (Pk : Packing F K M P) (J : Finset (Fin M)),
    0 < P → J.card ≤ P → P ≤ K + 1 → ∀ T T' : F[X], T.degree < (2 * (K + P) - 1 : ℕ) →
      T'.degree < (2 * (K + P) - 1 : ℕ) → (∀ j ∈ J, T.eval (Pk.pt j) = T'.eval (Pk.pt j)) →
      (∀ k, T.eval (Pk.sec k) = T'.eval (Pk.sec k)) → ∀ (W : F[X]) (v : Fin 2 → Fin M → F),
        (univ.filter fun c : Fin 2 → Fin (K + P) → F =>
            T + Pk.zero * (rowOf (c 0) + X ^ (P - 1) * rowOf (c 1)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card
          = (univ.filter fun c : Fin 2 → Fin (K + P) → F =>
            T' + Pk.zero * (rowOf (c 0) + X ^ (P - 1) * rowOf (c 1)) = W ∧
              ∀ i, Pk.shown J (c i) = v i).card

/-- **The distance of the words that are zero at the secret points.** Two different words of degree
below `d` that agree at the `K` secret points differ on at least `M + 1 - d + K` of the `M` columns. -/
def SubcodeDistance : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (K M P : ℕ) (Pk : Packing F K M P) (d : ℕ) (g h : F[X]),
    g.degree < d → h.degree < d → g ≠ h → (∀ k, g.eval (Pk.sec k) = h.eval (Pk.sec k)) →
      M + 1 + K ≤ (diff Pk.toColumns g h).card + d

/-- **That code at the transform's sizes of proofs/nunatak-ot.md.** With `M = 24,576`, `K = 7,845`, `P = 219 + 128` and words of
degree below `2(K + P) - 1` that are zero at the secret points, the bound `M + 1 - d + K` of
`SubcodeDistance` is `16,039`, under `2 · 8,192`; `8,019` is the largest `D` with `2D` under it; and `(1 - 8019/24576)^219`
lies above `2^-128` and at most `2^-124` (arithmetic alone). -/
def SubcodeSizes : Prop :=
  24576 + 1 - (2 * (7845 + (219 + 128)) - 1) + 7845 = 16039 ∧ 16039 < 2 * 8192 ∧
    2 * 8019 < 16039 ∧ 16039 ≤ 2 * 8020 ∧
    (2 : ℝ) ^ (-(128 : ℤ)) < (1 - (8019 : ℝ) / 24576) ^ 219 ∧
    (1 - (8019 : ℝ) / 24576) ^ 219 ≤ (2 : ℝ) ^ (-(124 : ℤ))

end Packed
