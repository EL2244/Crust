import Faest.QProof.ConcreteNum
/-! Executed, not proved: the limits of the bounds that the texts quote beside the rows of `QConcrete`. -/
namespace Test.Figures
open Faest Ctx

def sets128 : List ParamSet := [.f128s, .f128f, .em128s, .em128f]
def sets : List ParamSet := sets128 ++ [.f192s, .f192f, .f256s, .f256f, .em192s, .em192f, .em256s, .em256f]
def ctx (s : ParamSet) : Ctx := faest s (tab0 _) false
def row (game : QGame) : QRow := { game, lq := (none, 0, 0) }

/-- The bound of the row, for a single query to each oracle, is at most its target. -/
def holds (s : ParamSet) (r : QRow) : Bool :=
  if r.prp then ccOK false (ctx s) r .prp 1 else ccOK false (ctx s) r .tree 1 && ccOK false (ctx s) r .mu 1

/-- The largest `n ≤ 64` with `p n`. -/
def largest (p : Nat → Bool) : Option Nat := (List.range 65).reverse.find? p

/-- For each game and set, `log₂` of the most signatures at which the bound is at most 1. -/
def signatures (l : List ParamSet) (f : QRow → QRow) : List (List (Option Nat)) :=
  [.once, .rand, .det].map fun g => (l.map fun s => largest fun n => holds s (f { row g with lqs := n, lt := (0, 0, 0) })).eraseDups

-- With the trivial value for A5, the quantum bounds are void from `2^42` signatures (`2^41` if deterministic).
#guard signatures sets ({ · with noA5 := true }) = [[some 41], [some 41], [some 40]]
-- From single-key security at `λ = 128`, they are void from `2^50` signatures (`2^49` if deterministic).
#guard signatures sets128 ({ · with prp := true }) = [[some 49], [some 49], [some 48]]
-- At `λ = 128` and `2^64` signatures, `-log₂` of the bound for a single query, rounded down.
#guard ([QGame.once, .rand, .det].map fun g => sets128.map fun s => largest fun t => holds s { row g with lt := (t, t, t) }) =
  [[some 30, some 30, some 29, some 29], [some 30, some 30, some 29, some 29], [some 28, some 28, some 27, some 27]]

/-- For both notions and both assumptions on many trees: the row holds for a forger that also verifies `v` signatures. -/
def verifying (s : ParamSet) (r : QRow) (v : Nat) : List Bool :=
  let C := ctx s
  let q := 2 ^ (r.logQ C.P.lam).getD 0
  let h (t : Tag) := qBudget q (2 ^ r.lqs) t + v * match t with
    | .H0 => if C.P.em then 0 else 1
    | .H1 => C.P.tau + 1
    | .H5 => C.P.nmult
    | .H21 | .H22 | .H23 => 1
    | _ => 0
  [false, true].flatMap fun suf => [.tree, .mu].map fun mode => ccOK suf C r mode q h

-- With a budget for each hash, the first three rows also hold for a forger that verifies `2^51` signatures, or all `2^64` at
-- `λ = 192, 256`. The advantages keep their values: the key tests for these queries to `H₅` are classical work.
-- At `λ = 128` the bounds exceed 1 from `2^56` verifications, with a single other query to each oracle.
#guard sets.all fun s => (qRows.take 3).all fun r => (verifying s r (if s ∈ sets128 then 2 ^ 51 else 2 ^ 64)).all id
#guard sets128.all fun s => [.once, .rand, .det].all fun g => !(verifying s { row g with lq := (some 0, 0, 0), lt := (0, 0, 0) } (2 ^ 56)).any id

/-- Cipher calls of one signature (`W` in the paper). -/
def work (C : Ctx) : Nat :=
  (C.P.L - 1) * nblk (2 * C.P.lam) + C.P.L * (nblk ((if C.P.em then 2 else 4) * C.P.lam) + nblk C.P.lhat)

-- `EufCmaPRP` sums `nh · τ · qs` advantages. Key search gives each the value `qs · W / 2^λ`, since the reduction simulates the signer.
#guard (sets128.map fun s => let C := ctx s; largest fun n => C.nh * C.P.tau * 2 ^ n * (2 ^ n * work C) < 2 ^ 128) =
  [some 51, some 52, some 51, some 52]

-- Independent blocks in the ideal world cost at most a factor `1 + 2^-45` at `2^64` signatures.
#guard sets.all fun s => (ctx s).renyi (2 ^ 64) ^ (ctx s).nh ≤ 1 + 1 / 2 ^ 45
-- At `η = 2^-10`, the advantages against A3 and A4 are multiplied by at most `22 (λ + 1)`.
#guard sets.all fun s => let C := ctx s; let η : Rat := 1 / 2 ^ 10
  (1 + η) ^ C.nh * (16 / 3) * (1 + η) / (1 - (1 + η) * C.qRho) ≤ 22

end Test.Figures
