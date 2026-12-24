import Quantum.Proof.Compressed.Defs
/-! # The fold with samples: definitions and statements

This module defines the objects behind one fold round of the outer proof's opening, with its samples, as in section
7.3 of specs/aggregate-proof-system.md. It also states the lemmas that bound the round's error as in section 9. The
field `E` stands for E_2, and every statement but `FoldListStmt` takes it finite and of characteristic 2, where
addition is also subtraction. Row `x` lies at the point `xs x`, which is cm(x), and `X` is the code's variable Z. A
word gives each column a value at each row, a tuple gives each column a polynomial, and sets of tuples are counted by
`encard`. -/
open Compressed

open Polynomial

namespace Aggregate.Iop

variable {E : Type} [Field E] {R : Type} {N n T nz : ℕ}

/-- Column `t` of a word, tuple or weight with `T + T` columns. A fold pairs column `t` with column `t + T`, so `T` stands
for 2^c. -/
def lo (W : Fin (T + T) → R) (t : Fin T) : R := W (Fin.castAdd T t)

/-- Column `t + T` of a word, tuple or weight with `T + T` columns. It is the partner of column `t` in a fold. -/
def hi (W : Fin (T + T) → R) (t : Fin T) : R := W (Fin.natAdd T t)

/-- The list of a word `w`: the tuples of polynomials over `E` of degree at most `D`, one for each column. Each tuple
agrees with `w` in all columns on at least `a` rows, where row `x` is read at the point `xs x`. -/
def listOf (xs : Fin N → E) (D a : ℕ) (w : Fin n → Fin N → E) : Set (Fin n → E[X]) :=
  {P | (∀ t, (P t).natDegree ≤ D) ∧ a ≤ Set.ncard {x | ∀ t, (P t).eval (xs x) = w t x}}

/-- The polynomial al + be X of degree at most one, for the pair (al, be). -/
noncomputable def lin (α : E × E) : E[X] := C α.1 + C α.2 * X

/-- The word g + alpha f with alpha = `lin α`. At row `x`, column `t` holds column `t` of `w` plus alpha at `xs x` times
column `t + T` of `w`. -/
noncomputable def mix (xs : Fin N → E) (α : E × E) (w : Fin (T + T) → Fin N → E) :
    Fin T → Fin N → E :=
  fun t x => lo w t x + (lin α).eval (xs x) * hi w t x

/-- The pretenders: pairs (alpha, P) where P lies in the list of `mix xs α w` at threshold `a + 1`. No tuple W in the list
of `w` at threshold `a` may give P = G + alpha F in every column, with G and F the two halves of W. -/
def pretenders (xs : Fin N → E) (D a : ℕ) (w : Fin (T + T) → Fin N → E) :
    Set ((E × E) × (Fin T → E[X])) :=
  {p | p.2 ∈ listOf xs D (a + 1) (mix xs p.1 w) ∧
    ¬ ∃ W ∈ listOf xs D a w, ∀ t, p.2 t = lo W t + lin p.1 * hi W t}

/-- The pair `p` = (alpha, P) lies on the line of the pairs `p₁` and `p₂`, with each alpha read as a polynomial by `lin`.
In each column, (alpha_2 + alpha_1)(P + P_1) = (alpha + alpha_1)(P_2 + P_1) holds as an identity of polynomials. The
definition does not ask that the three pairs be pretenders. -/
def OnLine (p₁ p₂ p : (E × E) × (Fin T → E[X])) : Prop :=
  ∀ t, (lin p₂.1 + lin p₁.1) * (p.2 t + p₁.2 t) = (lin p.1 + lin p₁.1) * (p₂.2 t + p₁.2 t)

/-- The sum of a tuple at a sample (z, y): the sum over columns `t` of y^t P_t(z). The power y^0 is 1 for every y. -/
noncomputable def sumAt (zy : E × E) (P : Fin n → E[X]) : E :=
  ∑ t : Fin n, zy.2 ^ (t : ℕ) * (P t).eval zy.1

/-- A pair (alpha, P) is consistent with the samples `pt` and the values `b₁`, `b₂`. For every sample s = (z_s, y_s), the
sum of P at s equals b1_s + alpha(z_s) b2_s. -/
def Consistent (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E) (α : E × E) (P : Fin T → E[X]) : Prop :=
  ∀ s, sumAt (pt s) P = b₁ s + (lin α).eval (pt s).1 * b₂ s

/-- A tuple W = (G, F) meets sample s if the sums of G and F at that sample are b1_s and b2_s. It is near if it misses at
most one sample. -/
def Near (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E) (W : Fin (T + T) → E[X]) : Prop :=
  Set.ncard {s | ¬ (sumAt (pt s) (lo W) = b₁ s ∧ sumAt (pt s) (hi W) = b₂ s)} ≤ 1

/-- The bad event for few pretenders. Some values `b₁`, `b₂` give at least `astar` pairs alpha a consistent pretender. -/
def FewEvent (xs : Fin N → E) (D a : ℕ) (w : Fin (T + T) → Fin N → E) (astar : ℕ)
    (pt : Fin nz → E × E) : Prop :=
  ∃ b₁ b₂ : Fin nz → E, astar ≤
    Set.ncard {α : E × E | ∃ P, (α, P) ∈ pretenders xs D a w ∧ Consistent pt b₁ b₂ α P}

/-- The bad event for near tuples. Some values `b₁`, `b₂` make two distinct tuples of the list of `w` at threshold `a`
both near. -/
def NearEvent (xs : Fin N → E) (D a : ℕ) (w : Fin (T + T) → Fin N → E)
    (pt : Fin nz → E × E) : Prop :=
  ∃ b₁ b₂ : Fin nz → E, ∃ W₁ ∈ listOf xs D a w, ∃ W₂ ∈ listOf xs D a w,
    W₁ ≠ W₂ ∧ Near pt b₁ b₂ W₁ ∧ Near pt b₁ b₂ W₂

/-- A draw of samples is good if neither `FewEvent` nor `NearEvent` holds for it. -/
def Good (xs : Fin N → E) (D a : ℕ) (w : Fin (T + T) → Fin N → E) (astar : ℕ)
    (pt : Fin nz → E × E) : Prop :=
  ¬ FewEvent xs D a w astar pt ∧ ¬ NearEvent xs D a w pt

/-- The points z_s of the samples are pairwise distinct, as the verifier requires after each draw of points. The values
y_s may repeat. -/
def Distinct (pt : Fin nz → E × E) : Prop := Function.Injective fun s => (pt s).1

/-- The folded word. It maps each pair of columns (g, f) to (1 + r) g + (r + beta cm(x)) f at row `x`. -/
def foldWord (xs : Fin N → E) (r β : E) (w : Fin (T + T) → Fin N → E) : Fin T → Fin N → E :=
  fun t x => (1 + r) * lo w t x + (r + β * xs x) * hi w t x

/-- The folded tuple. Each pair of columns (G, F) becomes (1 + r) G + (r + beta X) F. -/
noncomputable def foldTuple (r β : E) (W : Fin (T + T) → E[X]) : Fin T → E[X] :=
  fun t => C (1 + r) * lo W t + (C r + C β * X) * hi W t

/-- A tuple meets every V_s at the points that served the fold. For every sample s, its sum at (z_s, y_s) equals V_s = (1
+ r) b1_s + (r + beta z_s) b2_s. -/
def MeetsV (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E) (r β : E) (P : Fin T → E[X]) : Prop :=
  ∀ s, sumAt (pt s) P = (1 + r) * b₁ s + (r + β * (pt s).1) * b₂ s

/-- The value of a tuple under a weight: the sum over columns `t` of `u t` applied to P_t. Each `u t` is any E-linear form
on polynomials, which covers weights on the coefficients of one column. -/
noncomputable def value (u : Fin n → Module.Dual E E[X]) (P : Fin n → E[X]) : E :=
  ∑ t : Fin n, u t (P t)

/-- The folded weight. Column `t` gets (1 + r) times the form of column `t` plus r times the form of column `t + T`. -/
noncomputable def foldWeight (r : E) (u : Fin (T + T) → Module.Dual E E[X]) :
    Fin T → Module.Dual E E[X] :=
  fun t => (1 + r) • lo u t + r • hi u t

/-- The claim after a fold round: c0 + r (claim + c2 + r c2) + beta (e0 + r (e0 + e1)). This is the update of step 1 of
the opening in section 7.3 of specs/aggregate-proof-system.md. -/
def newClaim (claim c0 c2 e0 e1 r β : E) : E :=
  c0 + r * (claim + c2 + r * c2) + β * (e0 + r * (e0 + e1))

/-- The bound K = max(q, C(N, 2)), where `q` is the size of the field and `N` the length of the code. -/
def bigK (q N : ℕ) : ℕ := max q (N.choose 2)

/-- The ratio rho = (D + T) / q, where `T` stands for 2^c. -/
def rho (q D T : ℕ) : ℚ := ((D : ℚ) + T) / q

/-- The bound on the chance of `FewEvent`: (q^2 L)^3 rho^nz / (a* (a* - 1) (a* - K)), computed in rationals. Here a* is
`astar`, K is `bigK q N` and rho is `rho q D T`. With five samples, a* = 3q/2 and K = q, it is the first term of
epsilon in section 9 of specs/aggregate-proof-system.md. -/
def eD (q N D T L nz astar : ℕ) : ℚ :=
  ((q : ℚ) ^ 2 * L) ^ 3 * rho q D T ^ nz /
    ((astar : ℚ) * ((astar : ℚ) - 1) * ((astar : ℚ) - bigK q N))

/-- The error of the event of near tuples: C(L, 2) C(nz, 2) rho^(nz - 2). With five samples it is the second term of
epsilon in section 9. -/
def eN (q D T L nz : ℕ) : ℚ := (L.choose 2 : ℚ) * (nz.choose 2 : ℚ) * rho q D T ^ (nz - 2)

/-- The Johnson bound on list size: floor(N (A - 1 - D) / ((A - 1)^2 - N D)). It is computed in natural numbers, where
subtraction stops at zero. -/
def listBound (N D A : ℕ) : ℕ := N * (A - 1 - D) / ((A - 1) ^ 2 - N * D)

/-- The line lemma, over any finite field of characteristic 2 with distinct row points. Let `p₁` and `p₂` be pretenders
with different alpha. Then at most K = `bigK` of the field size and `N` pretenders lie on their line. -/
def FoldLineStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (N T D a : ℕ) (xs : Fin N → E)
    (w : Fin (T + T) → Fin N → E) (p₁ p₂ : (E × E) × (Fin T → E[X])),
    Function.Injective xs → p₁ ∈ pretenders xs D a w → p₂ ∈ pretenders xs D a w → p₁.1 ≠ p₂.1 →
    Set.encard {p | p ∈ pretenders xs D a w ∧ OnLine p₁ p₂ p} ≤ bigK (Fintype.card E) N

/-- The lemma on few pretenders, over any finite field of characteristic 2 with distinct row points. Assume every list of
a word g + alpha f at threshold `a + 1` has at most `L` tuples, and `astar` exceeds K. Draw `nz` samples uniformly
after the word is fixed. Then the chance of `FewEvent` is at most `eD`. -/
def FoldFewStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (N T D a nz L astar : ℕ) (xs : Fin N → E)
    (w : Fin (T + T) → Fin N → E),
    Function.Injective xs → (∀ α, (listOf xs D (a + 1) (mix xs α w)).encard ≤ L) →
    bigK (Fintype.card E) N < astar →
    chance {pt : Fin nz → E × E | FewEvent xs D a w astar pt} ≤
      eD (Fintype.card E) N D T L nz astar

/-- The lemma on near tuples, over any finite field of characteristic 2. Assume the list of `w` at threshold `a` has at
most `L` tuples, and there are at least two samples. Then, over a uniform draw of the samples, the chance of
`NearEvent` is at most `eN`. -/
def FoldNearStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (N T D a nz L : ℕ) (xs : Fin N → E)
    (w : Fin (T + T) → Fin N → E),
    (listOf xs D a w).encard ≤ L → 2 ≤ nz →
    chance {pt : Fin nz → E × E | NearEvent xs D a w pt} ≤ eN (Fintype.card E) D T L nz

/-- The lemma on far tuples, over any finite field of characteristic 2. Let the points z_s be distinct and let the tuple W
not be near. Then at most one pair (r, beta) with r != 1 makes the folded tuple (1 + r) G + (r + beta X) F meet every
V_s. -/
def FoldFarStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (T nz : ℕ) (pt : Fin nz → E × E)
    (b₁ b₂ : Fin nz → E) (W : Fin (T + T) → E[X]),
    Distinct pt → ¬ Near pt b₁ b₂ W →
    Set.ncard {d : E × E | d.1 ≠ 1 ∧ MeetsV pt b₁ b₂ d.1 d.2 (foldTuple d.1 d.2 W)} ≤ 1

/-- This is the fold lemma, over any finite field of characteristic 2 with Q elements. Assume the list of `w` at degree
bound `D` and threshold `a` has at most `L` tuples, the samples `pt` are `Good` for `astar`, and their points z_s are
pairwise distinct. Also assume every tuple of that list that is `Near` for `b₁` and `b₂` has a value under `u` other
than `claim`. Fix `c0`, `c2`, `e0` and `e1`. Then at most 2 Q + `astar` + `L` pairs (r, beta) with r != 1 let some
tuple of the folded word's list, at degree bound `D` and threshold `a + 1`, meet `newClaim` under the folded weight
and meet every V_s. -/
def FoldFoldStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (N T D a nz L astar : ℕ) (xs : Fin N → E)
    (w : Fin (T + T) → Fin N → E) (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E)
    (u : Fin (T + T) → Module.Dual E E[X]) (claim c0 c2 e0 e1 : E),
    (listOf xs D a w).encard ≤ L → Good xs D a w astar pt → Distinct pt →
    (∀ W ∈ listOf xs D a w, Near pt b₁ b₂ W → value u W ≠ claim) →
    Set.ncard {d : E × E | d.1 ≠ 1 ∧ ∃ P ∈ listOf xs D (a + 1) (foldWord xs d.1 d.2 w),
      value (foldWeight d.1 u) P = newClaim claim c0 c2 e0 e1 d.1 d.2 ∧
        MeetsV pt b₁ b₂ d.1 d.2 P} ≤ 2 * Fintype.card E + astar + L

/-- The Johnson bound, over any field with distinct row points. Assume N D < (A - 1)^2 and a threshold `a` of at least A -
1. Then the list of any word at threshold `a` has at most `listBound N D A` tuples, which supplies the bound `L` of
the other lemmas. -/
def FoldListStmt : Prop :=
  ∀ (E : Type) [Field E] (N n D A a : ℕ) (xs : Fin N → E) (w : Fin n → Fin N → E),
    Function.Injective xs → N * D < (A - 1) ^ 2 → A - 1 ≤ a →
    (listOf xs D a w).encard ≤ listBound N D A

end Aggregate.Iop
