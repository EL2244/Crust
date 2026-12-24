import Aggregate.Outer.Statement.Basis
/-! # Round errors of the outer proof's opening, one for each run of draws

This module defines when a protocol tree is doomed under a list of errors, one for each run of draws still to come,
when some prover passes each run with at least a listed chance, and when every path that does not refuse has a given
number of runs of draws. It gives the errors of the opening's runs from the table of section 9 of specs/aggregate-proof-system.md, each taken after its nonce
where it has one. It lists these errors, and an honest prover's chances, in
the order of the verifier's draws, and it takes the entries for the rounds before the opening as a given list. It then
states round-by-round soundness and completeness of the outer check with these lists, and how doom run by run relates to doom under a single bound. Last, it
states that `Candidates`, the list of candidate witnesses, is the set of tables of
the tuples in the decoding list of level 0. -/

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

/-- A protocol tree is doomed under a list of bounds, one for each run of draws still to come, in order. A refusal is
doomed, and a claim handed on is doomed if no bound is left and the claim fails `R`. A prover message is doomed if
every message leads to doom, a run of draws with head bound κ is doomed if the draws that leave the rest undoomed have
chance at most κ, and a run of draws with no bound left is not doomed. -/
def DoomedBy {S : Type} (R : S → Prop) : List ℚ → Prot S → Prop
  | _, .done none => True
  | ks, .done (some s) => ks = [] ∧ ¬ R s
  | ks, .send _ k => ∀ m, DoomedBy R ks (k m)
  | [], .chal _ _ _ => False
  | κ :: ks, .chal _ μ k => Pr μ {c | ¬ DoomedBy R ks (k c)} ≤ ENNReal.ofReal κ

/-- `Rounds p m` says that every path of the protocol tree `p` that does not refuse has exactly `m` runs of draws. A
refusal satisfies it for any `m`, and a handed-on claim needs `m = 0`. A prover message passes `m` on to every
continuation, and a run of draws needs `0 < m` and `m - 1` runs after each draw. -/
def Rounds {S : Type} : Prot S → ℕ → Prop
  | .done none, _ => True
  | .done (some _), m => m = 0
  | .send _ k, m => ∀ x, Rounds (k x) m
  | .chal _ _ k, m => 0 < m ∧ ∀ c, Rounds (k c) (m - 1)

/-- `SurvBy R ks p` says that some prover passes each run of draws of `p` with at least the matching chance in `ks` and
ends at an output that meets `R`. A refusal never survives, an output survives if the list is empty and `R` holds, and
a message step survives if some message does. A run of draws needs a non-empty list, and the draws that survive for
its tail must have chance at least its head. -/
def SurvBy {S : Type} (R : S → Prop) : List ℚ → Prot S → Prop
  | _, .done none => False
  | ks, .done (some s) => ks = [] ∧ R s
  | ks, .send _ k => ∃ m, SurvBy R ks (k m)
  | [], .chal _ _ _ => False
  | δ :: ks, .chal _ μ k => ENNReal.ofReal δ ≤ Pr μ {c | SurvBy R ks (k c)}

section Lines
variable (q nz : ℕ)

/-- This is the error of the first points of a level `l`, where `n` counts the variables left after all folds of that
level. It is the bound `pointsLine` for a code of length 2^(n + rate) and degree 2^n - 1 + k, with list size `l.L`,
`nz` points and k - 1 folds left after the coming one. This run has no nonce. -/
def lineFirst (n : ℕ) (l : Lv) : ℚ :=
  pointsLine q (2 ^ (n + l.rate)) (2 ^ n - 1 + l.k) l.L nz (l.k - 1)

/-- The error of a merge: 1/q times `pass (powG 1)`, the chance that its 14-bit nonce passes. -/
def lineMerge : ℚ := pass (powG 1) / q

/-- The error of the query round of level `l` with `n` variables left. It is ((A + k - 2) / 2^(n + rate))^t + 1/q, with A
+ k - 2 computed in natural numbers, times the chance `pass l.gq` that the level's nonce passes. -/
def lineIndex (n : ℕ) (l : Lv) : ℚ :=
  ((((l.A + l.k - 2 : ℕ) : ℚ) / ((2 ^ (n + l.rate) : ℕ) : ℚ)) ^ l.t + 1 / q) * pass l.gq

/-- This is the error of the fold of level `l` that leaves `c` folds, where `n` counts the variables left after all folds
of that level. It adds (2q + floor(3q/2) + L) / q^2 and, when `c` is positive, the bound `pointsLine` of the next
points, with c - 1 folds left after the coming one. It multiplies the whole sum by `pass (powG 4)`, the chance that
the 16-bit nonce passes. -/
def lineFold (n : ℕ) (l : Lv) (c : ℕ) : ℚ :=
  (((2 * q + 3 * q / 2 + l.L : ℕ) : ℚ) / (q : ℚ) ^ 2 +
    if c = 0 then 0 else pointsLine q (2 ^ (n + l.rate)) (2 ^ n - 1 + l.k) l.L nz (c - 1)) *
      pass (powG 4)

/-- The error of one final sumcheck round after the last level: 2/q times `pass (powG 2)`, the chance that its nonce
passes. -/
def lineFinal : ℚ := 2 / q * pass (powG 2)

theorem lines_parts (n : ℕ) (l : Lv) :
    l.lines q nz n = [lineFirst q nz n l, lineMerge q, lineIndex q n l] ++
      (List.range l.k).map (lineFold q nz n l) := rfl

/-- The errors of the folds of one level, from the fold that leaves `c` folds down to the last fold. Between two
consecutive folds the list holds the error `lineMerge` of a merge. -/
def linesFolds (n : ℕ) (l : Lv) : ℕ → List ℚ
  | 0 => [lineFold q nz n l 0]
  | c + 1 => lineFold q nz n l (c + 1) :: lineMerge q :: linesFolds n l c

/-- The errors of the opening from a level on, where `before` is the count of variables before that level's folds. For
each level the list holds its folds; a level that is not last then holds the next level's first points and its own
query round, and the last level holds its query round and one final round for each variable left. -/
def linesLevels : ℕ → List Lv → List ℚ
  | _, [] => []
  | before, [l] => linesFolds q nz (before - l.k) l (l.k - 1) ++
      lineIndex q (before - l.k) l :: List.replicate (before - l.k) (lineFinal q)
  | before, l :: l' :: rest => linesFolds q nz (before - l.k) l (l.k - 1) ++
      lineFirst q nz (before - l.k - l'.k) l' :: lineIndex q (before - l.k) l ::
        linesLevels (before - l.k) (l' :: rest)

/-- This lists the errors of the whole check with parameters `kd` in order, where `fl` is the given list of errors for the
rounds before the opening. With no level the list is `fl`. Otherwise it holds the error of the first points of level
0, then `fl`, then the errors of the levels from `kd.mu` variables on. -/
def linesCheck (kd : Kind) (fl : List ℚ) : List ℚ :=
  match kd.levels with
  | [] => fl
  | l :: _ => lineFirst q nz (kd.mu - l.k) l :: fl ++ linesLevels q nz kd.mu kd.levels

/-- This is the chance claimed for an honest prover at the fold that leaves `c` folds. It is the chance `pass (powG 4)`
that the nonce passes, times 1 - (1 + e) / `q`. The 1 pays for the test r != 1, and e is 0 if `c` = 0 and otherwise
the number of pairs among the `nz` next points, whose z must be distinct. -/
def honestFold (c : ℕ) : ℚ :=
  pass (powG 4) * (1 - (1 + if c = 0 then 0 else (nz.choose 2 : ℚ)) / q)

/-- This is the chance claimed for an honest prover that `nz` fresh points have distinct z. It is 1 less the number of
pairs among the `nz` points divided by `q`. -/
def honestPoints : ℚ := 1 - (nz.choose 2 : ℚ) / q

/-- This lists the honest chances for the folds of one level, in the order of `linesFolds`. It runs from the fold that
leaves the given number of folds to the last fold. Between two folds stands a merge, whose entry is the chance `pass
(powG 1)` of its nonce alone. -/
def honestFolds : ℕ → List ℚ
  | 0 => [honestFold q nz 0]
  | c + 1 => honestFold q nz (c + 1) :: pass (powG 1) :: honestFolds c

/-- This lists the honest chances of the opening from a level `l` on, in the order of `linesLevels`, where `before` counts
the variables before that level. A level that is not last gives its folds, the next level's first points and its query
round with `pass l.gq`, and the later levels follow from `before - l.k` variables. The last level gives its folds, its
query round with `pass l.gq`, and then `before - l.k` last rounds with `pass (powG 2)` each. -/
def honestLevels : ℕ → List Lv → List ℚ
  | _, [] => []
  | before, [l] => honestFolds q nz (l.k - 1) ++
      pass l.gq :: List.replicate (before - l.k) (pass (powG 2))
  | before, l :: l' :: rest => honestFolds q nz (l.k - 1) ++
      honestPoints q nz :: pass l.gq :: honestLevels (before - l.k) (l' :: rest)

/-- This lists the honest chances of the whole check. The entry `honestPoints` for the first points comes first, then the
given chances `fl` of the rounds before the opening, then the chances of the opening on `kd.levels` from `kd.mu`
variables. The order is that of `linesCheck` when `kd` has at least one level. -/
def honestCheck (kd : Kind) (fl : List ℚ) : List ℚ :=
  honestPoints q nz :: fl ++ honestLevels q nz kd.mu kd.levels

end Lines

/-- Claims round-by-round soundness of the check `outerCheck`, with one error line for each run of draws in the order
`linesCheck` gives: level 0's first points, the front's lines `fl`, then the opening's levels. The hypotheses are that
`E` is finite of characteristic 2, the first level is `l`, `2 ≤ nz`, the levels pass `levelsOk` at `κ`, `cm` is
injective below 2^27, and `f` is zero from column `cols` on. The front `front` has `fl.length` runs on each path, and
for each table `W` that vanishes from `cols * 2 ^ (kd.mu - l.k)` on and is no witness, the front is doomed run by run
at the lines `fl` for the claim that the weights `o.2` against `W` sum to `o.1`. If moreover no element of
`Candidates`, the list of candidate witnesses, is a witness, then `outerCheck` is doomed run by run at the lines
`linesCheck`. The bound `κ` serves only the tests of `levelsOk`, since each line is named. -/
def RbEachStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz cols : ℕ) (κ : ℚ)
    (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (Wit : (ℕ → K) → Prop)
    (front : Prot (E × (ℕ → E))) (fl : List ℚ) (f : ℕ → ℕ → K),
    kd.levels = l :: rest → 2 ≤ nz → levelsOk (Fintype.card E) nz κ kd.mu kd.levels →
    Set.InjOn cm (Set.Iio (2 ^ 27)) → (∀ x t, cols ≤ t → f x t = 0) → Rounds front fl.length →
    (∀ W : ℕ → K, (∀ y, cols * 2 ^ (kd.mu - l.k) ≤ y → W y = 0) → ¬ Wit W →
      DoomedBy (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) fl front) →
    (∀ W ∈ Candidates cm kd.mu l f, ¬ Wit W) →
    DoomedBy (fun _ => True) (linesCheck (Fintype.card E) nz kd fl)
      (outerCheck nz (fun x => algebraMap K E (cm x)) kd front fun x t => algebraMap K E (f x t))

/-- Claims that doom under one bound and doom run by run agree. A tree doomed at bound `κ` whose paths all have `m` runs
of draws is doomed run by run at `m` copies of `κ`. Conversely, a tree doomed run by run at the lines `ks`, each at
most `κ`, is doomed at `κ`. -/
def DoomedByBridgeStmt : Prop :=
  ∀ (S : Type) (R : S → Prop) (p : Prot S) (κ : ℚ) (m : ℕ) (ks : List ℚ),
    (Doomed (ENNReal.ofReal κ) R p → Rounds p m → DoomedBy R (List.replicate m κ) p) ∧
    (DoomedBy R ks p → (∀ x ∈ ks, x ≤ κ) → Doomed (ENNReal.ofReal κ) R p)

/-- This states completeness of the check `outerCheck`, run by run, over a field `K` and a finite field `E` of
characteristic 2 that is a `K`-algebra. The levels of `kd` start with `l` and pass `levelsOk` at the size of `E`, `nz`
and `κ`. The rows `f` of level 0 are honest for the table `W` in the sense of `Honest`. The rounds `front` before the
opening survive with the chances `fl` and hand on a value and weights such that the weighted sum of the first
2^`kd.mu` entries of `W` equals the value. Then some prover reaches acceptance in `outerCheck` on `f` and passes each
run of draws with at least its chance in `honestCheck`, taken at the size of `E`. -/
def RbEachCompleteStmt : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2] (nz : ℕ) (κ : ℚ)
    (cm : ℕ → K) (kd : Kind) (l : Lv) (rest : List Lv) (front : Prot (E × (ℕ → E)))
    (fl : List ℚ) (W : ℕ → K) (f : ℕ → ℕ → K),
    kd.levels = l :: rest → levelsOk (Fintype.card E) nz κ kd.mu kd.levels → Honest cm kd.mu l W f →
    SurvBy (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) fl front →
    SurvBy (fun _ => True) (honestCheck (Fintype.card E) nz kd fl)
      (outerCheck nz (fun x => algebraMap K E (cm x)) kd front fun x t => algebraMap K E (f x t))

/-- This table lists the low parts of the 2^k polynomials of the tuple `P`, one polynomial after the other. Entry `y` is
`coord` at j = y mod 2^n, the coefficient of the basis polynomial bas_j, in polynomial number floor(y / 2^n). Entries
past the first 2^(n + k) are zero. -/
noncomputable def tupleTable {K : Type} [Field K] (n k : ℕ) (P : Fin (2 ^ k) → K[X]) (y : ℕ) : K :=
  if h : y / 2 ^ n < 2 ^ k then coord (y % 2 ^ n) (P ⟨y / 2 ^ n, h⟩) else 0

/-- Claims that `Candidates`, the list of candidate witnesses, is the image under `tupleTable` of the list that `listOf`
defines. That list is taken on the word whose column `t` at row `x` is `f x t`, at the points `cm x` for `x < 2 ^ (mu
- l.k + l.rate)`, with degree `2 ^ (mu - l.k) - 1 + l.k` and agreement `l.A - 1`. The hypotheses are `l.k ≤ mu` and
`l.k ≤ 2 ^ (mu - l.k)`. -/
def LamListStmt : Prop :=
  ∀ (K : Type) [Field K] (cm : ℕ → K) (mu : ℕ) (l : Lv) (f : ℕ → ℕ → K),
    l.k ≤ mu → l.k ≤ 2 ^ (mu - l.k) →
    Candidates cm mu l f = tupleTable (mu - l.k) l.k ''
      listOf (fun x : Fin (2 ^ (mu - l.k + l.rate)) => cm x) (2 ^ (mu - l.k) - 1 + l.k) (l.A - 1)
        (fun (t : Fin (2 ^ l.k)) (x : Fin (2 ^ (mu - l.k + l.rate))) => f x t)

end Aggregate.Iop
