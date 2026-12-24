import Aggregate.Outer.Statement.ClaimFold
import Aggregate.Outer.Statement.Decoder
/-! # Parameters and soundness statements of the outer proof at its twelve systems

This module lists the parameters of the outer proof for each of the twelve systems of section 10 of specs/aggregate-proof-system.md. It states the claims that
these parameters must meet. The claims cover the round errors of the verifier
in section 7, the count of its runs of draws, the extractor at level 0, and the bounds that the fold of claims in
section 8 needs. The systems, trees and verifier are those defined by the imported modules; this module adds no new
verifier. -/
open Aggregate.Iop.Fields Aggregate.Iop.Levels

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Mod.Systems

/-- The parameters of one system of the outer proof. `pin` holds the system byte, the circuit layout, `MU`, `MR` (as `M`),
the number of table coordinates (4, for sixteen tables) and the count of committed columns at level 0. `kind` holds
`mu`, `sl`, `gm` and the levels, each with `(k, rate, gq, t)`, an agreement `A` and a list size `L`; `ln` is nu, `k`
is the count of inner proofs, and `Cz` is the constant CZ of the fold of claims. -/
structure System where
  pin : Pin
  kind : Kind
  (ln k Cz : ℕ)

/-- The twelve systems of the outer proof, by rising system byte: 16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52 and 54. Each
entry gives the layout and levels of section 10 of specs/aggregate-proof-system.md, with the agreement and list size
that the analysis picks for each level. -/
def systems : List System := [
  ⟨⟨16, ⟨20, 6, 0, 136, 1, 14, 8, 360448⟩, 20, 19, 4, 42⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩,
    8, 1, 19⟩,
  ⟨⟨18, ⟨20, 6, 0, 136, 1, 14, 8, 360448⟩, 20, 19, 4, 42⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩,
    8, 1, 19⟩,
  ⟨⟨20, ⟨22, 6, 0, 540, 2, 16, 9, 1441792⟩, 22, 21, 4, 42⟩,
    ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 15, 150, 16, 46835, 18807⟩]⟩,
    8, 4, 19⟩,
  ⟨⟨22, ⟨22, 6, 0, 540, 2, 16, 9, 1441792⟩, 22, 21, 4, 42⟩,
    ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩,
    8, 4, 19⟩,
  ⟨⟨24, ⟨20, 6, 0, 157, 1, 14, 8, 262144⟩, 20, 19, 4, 48⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩,
    10, 1, 19⟩,
  ⟨⟨26, ⟨20, 6, 0, 157, 1, 14, 8, 262144⟩, 20, 19, 4, 48⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩,
    10, 1, 19⟩,
  ⟨⟨28, ⟨22, 6, 0, 624, 2, 16, 9, 1048576⟩, 22, 21, 4, 48⟩,
    ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩,
    10, 4, 19⟩,
  ⟨⟨30, ⟨22, 6, 0, 624, 2, 16, 9, 1048576⟩, 22, 21, 4, 48⟩,
    ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 13, 402, 19, 23335, 36850⟩]⟩,
    10, 4, 19⟩,
  ⟨⟨48, ⟨20, 6, 0, 187, 1, 14, 9, 98304⟩, 21, 19, 4, 58⟩,
    ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩,
    12, 1, 21⟩,
  ⟨⟨50, ⟨20, 6, 0, 187, 1, 14, 9, 98304⟩, 21, 19, 4, 58⟩,
    ⟨20, 9, 465, [⟨6, 9, 213, 27, 379079, 489⟩, ⟨5, 14, 87, 17, 65870, 53729⟩]⟩,
    12, 1, 21⟩,
  ⟨⟨52, ⟨22, 6, 0, 744, 2, 16, 10, 393216⟩, 22, 21, 4, 58⟩,
    ⟨22, 10, 18, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩,
    12, 4, 21⟩,
  ⟨⟨54, ⟨22, 6, 0, 744, 2, 16, 10, 393216⟩, 22, 21, 4, 58⟩,
    ⟨22, 10, 18, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩,
    12, 4, 21⟩]

/-- The bound 2^-142 on the error of each round of the outer proof after its nonce. -/
def target : ℚ := 1 / 2 ^ 142

/-- The parameter sets of `systems` equal, in order, the entries of `Levels.classes` after its first twelve. The system
bytes of `systems` and all bytes of `Levels.classes`, taken together, are pairwise distinct. Each parameter set meets
`Levels.ClassOk` over a field of size 2^128, with five samples and the bound `target`. -/
def LevelsStmt : Prop :=
  systems.map System.kind = (classes.drop 12).map Prod.snd ∧
    (systems.map (·.pin.byte) ++ classes.map Prod.fst).Nodup ∧
    ∀ c ∈ systems, ClassOk (2 ^ 128) 5 target c.kind

/-- For each system, the layout and the parameter set agree on `mu` and `sl`. Let the levels be `l :: rest`, and take any
matrices `Ms`, any statement of at most 2^sl words, and any table `f` of level 0 that is zero at columns from
`c.pin.cols` on. Suppose that no element of `Candidates`, the list of candidate witnesses for `f` at level `l`, is a
witness of the constraint system. Then `check`, which runs steps 2 to 7 of the outer verifier on `f` with five
samples, is `Doomed` with error 2^-142 in each round. -/
def RoundsStmt : Prop :=
  ∀ c ∈ systems, c.pin.ly.mu = c.kind.mu ∧ c.pin.ly.sl = c.kind.sl ∧
    ∀ (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List K) (l : Lv) (rest : List Lv)
      (f : ℕ → ℕ → K),
      c.kind.levels = l :: rest → stmt.length ≤ 2 ^ c.pin.ly.sl → (∀ x t, c.pin.cols ≤ t → f x t = 0) →
      (∀ W ∈ Candidates cm c.pin.ly.mu l f, ¬ (c.pin.sys c.kind.gm Ms stmt).Witness W) →
      Doomed (ENNReal.ofReal (target : ℝ)) (fun _ => True)
        ((c.pin.sys c.kind.gm Ms stmt).check 5 cm (l :: rest) f)

/-- The count of runs of draws in one run of the outer verifier. It adds one run for step 2, 67 + 6 fv + lf + (m + 2) runs
for steps 3 to 6, and the runs of the opening given by `Levels.openRounds`. -/
def System.runs (c : System) : ℕ :=
  1 + (67 + 6 * c.pin.ly.fv + c.pin.ly.lf + (c.pin.ly.m + 2)) + openRounds c.kind.mu c.kind.levels

/-- Every system has from 219 to 241 runs of draws. Some system has exactly 241, and 241 is below 2^10. -/
def RunsStmt : Prop :=
  (∀ c ∈ systems, 219 ≤ c.runs ∧ c.runs ≤ 241) ∧ (∃ c ∈ systems, c.runs = 241) ∧ 241 < 2 ^ 10

open Aggregate.Iop.Decoder in
/-- For each system with first level `l`, some tuple `(l.A, m, B, M, low)` of extractor parameters lies in `choices`,
where `m` is the multiplicity. On the code of level 0, with `N` rows from `rowsOf` and degree `D` from `degOf`,
`Ledger` and `Serves` hold at `l.A - 1`, `m`, `B` and `M`. A solver in the sense of `Solves` exists on the points
`Fields.cm x`. The value `low` satisfies 1 <= low < m, and no `B'` and `M'` serve at `low`. The system commits at most
64 columns, and the gate count 64 times `products` times 2^15 is below 2^94.81. -/
def ExtStmt : Prop :=
  ∀ c ∈ systems, ∃ l rest m B M low, c.kind.levels = l :: rest ∧ (l.A, m, B, M, low) ∈ choices ∧
    let N := rowsOf c.kind.mu l
    let D := degOf c.kind.mu l
    Ledger N D (l.A - 1) m B M ∧ Serves N D (l.A - 1) m B M ∧
    (∃ sol, Solves (fun x : Fin N => cm x) D m B M sol) ∧
    (1 ≤ low ∧ low < m ∧ ∀ B' M', ¬ Serves N D (l.A - 1) low B' M') ∧
    c.pin.cols ≤ 64 ∧ (64 * products N D (l.A - 1) m B M * 2 ^ 15) ^ 100 < 2 ^ 9481

/-- For each system, the layout meets the bounds that the fold of claims of section 8 of specs/aggregate-proof-system.md
needs. These are `ln` + 2 <= `Cz` <= `MU`, 18 <= `M` (the specification's MR), `mu` <= `MU`, 2^(ln + 2) <= top - 2^sl,
and 2^ln - 64 < 2^16. The length of `ClaimFold.order` plus one, the count of rounds of the fold, equals `Cz` + 24,
which is 43 or 45. The error (6 k - 1) / 2^256 of the batching challenge gamma is at most 2^-218. -/
def FoldStmt : Prop :=
  ∀ c ∈ systems, c.ln + 2 ≤ c.Cz ∧ c.Cz ≤ c.pin.MU ∧ 18 ≤ c.pin.M ∧ c.pin.ly.mu ≤ c.pin.MU ∧
    2 ^ (c.ln + 2) ≤ c.pin.ly.top - 2 ^ c.pin.ly.sl ∧ 2 ^ c.ln - 64 < 2 ^ 16 ∧
    (ClaimFold.order c.pin.MU c.pin.M c.Cz).length + 1 = c.Cz + 24 ∧ c.Cz + 24 ∈ [43, 45] ∧
    ((6 * c.k - 1 : ℕ) : ℚ) / 2 ^ 256 ≤ 1 / 2 ^ 218

end Aggregate.Iop.Mod.Systems
