import Aggregate.Outer.Statement.Compiled
import Aggregate.Outer.Statement.Interpolation
open Aggregate.Iop.Fields Aggregate.Iop.Mod.Compiled

/-!
# The outer proof for the ring digest, for unregistered keys and for trees

These forms run the verifier of the outer proof at parameters of their own: twelve systems for the ring digest, ten for
unregistered keys and eighteen for trees. This file lists them and states their round errors, the
parameters of their list decoder, their folds of claims and the premise on rounds of the compile lemma. The matrices are
free. Extraction for the verifier is stated apart. This file states no parser of aggregates and no bound on a forger for these
forms, and none of its claims says what a witness means.
-/

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.More
open Aggregate.Iop Aggregate.Iop.Compile

/-- A system: its byte, layout, stack and columns, its grinding and levels (k, rate, gq, t, A, L), the count of proofs
that it verifies, and the free column coordinates of the accumulator. A tree fixes no coordinate and lists 0 there. -/
structure OuterSystem where
  pin : Pin
  kind : Kind
  (k Cz : ℕ)

/-- The systems for the ring digest. -/
def ring : List OuterSystem := [
  ⟨⟨17, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩, 1, 19⟩,
  ⟨⟨19, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩, 1, 19⟩,
  ⟨⟨21, ⟨22, 6, 0, 510, 2, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
    ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 15, 150, 16, 46835, 18807⟩]⟩, 4, 19⟩,
  ⟨⟨23, ⟨22, 6, 0, 510, 2, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
    ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩, 4, 19⟩,
  ⟨⟨113, ⟨20, 6, 0, 149, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩, 1, 19⟩,
  ⟨⟨115, ⟨20, 6, 0, 149, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩, 1, 19⟩,
  ⟨⟨117, ⟨22, 6, 0, 593, 2, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
    ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩, 4, 19⟩,
  ⟨⟨119, ⟨22, 6, 0, 593, 2, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
    ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 13, 402, 19, 23335, 36850⟩]⟩, 4, 19⟩,
  ⟨⟨25, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
    ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩, 1, 21⟩,
  ⟨⟨27, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
    ⟨20, 9, 465, [⟨6, 9, 213, 27, 379079, 489⟩, ⟨5, 14, 87, 17, 65870, 53729⟩]⟩, 1, 21⟩,
  ⟨⟨121, ⟨22, 6, 0, 713, 2, 16, 10, 589824⟩, 22, 21, 4, 55⟩,
    ⟨22, 10, 18, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 13, 89, 18, 372557, 9825⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩, 4, 21⟩,
  ⟨⟨123, ⟨22, 6, 0, 713, 2, 16, 10, 589824⟩, 22, 21, 4, 55⟩,
    ⟨22, 10, 18, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩, 4, 21⟩]

/-- The systems for unregistered keys. -/
def unregistered : List OuterSystem := [
  ⟨⟨109, ⟨20, 6, 0, 134, 1, 14, 8, 376832⟩, 20, 19, 4, 41⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩, 1, 20⟩,
  ⟨⟨111, ⟨20, 6, 0, 134, 1, 14, 8, 376832⟩, 20, 19, 4, 41⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩, 1, 20⟩,
  ⟨⟨13, ⟨20, 6, 0, 152, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
    ⟨20, 8, 401, [⟨6, 11, 411, 21, 772707, 538⟩, ⟨5, 15, 86, 16, 93175, 63839⟩]⟩, 1, 20⟩,
  ⟨⟨15, ⟨20, 6, 0, 152, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 13, 402, 19, 46671, 13999⟩]⟩, 1, 20⟩,
  ⟨⟨29, ⟨22, 6, 0, 605, 2, 16, 9, 1245184⟩, 22, 21, 4, 45⟩,
    ⟨22, 9, 465, [⟨6, 9, 218, 26, 1538342, 295⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩, 4, 20⟩,
  ⟨⟨31, ⟨22, 6, 0, 605, 2, 16, 9, 1245184⟩, 22, 21, 4, 45⟩,
    ⟨22, 9, 465, [⟨6, 8, 87, 30, 1076211, 289⟩, ⟨4, 10, 86, 24, 131538, 4880⟩, ⟨4, 13, 402, 19, 23335, 36850⟩]⟩, 4, 20⟩,
  ⟨⟨141, ⟨20, 6, 0, 172, 1, 14, 8, 212992⟩, 21, 19, 4, 51⟩,
    ⟨20, 8, 401, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩, 1, 21⟩,
  ⟨⟨143, ⟨20, 6, 0, 172, 1, 14, 8, 212992⟩, 21, 19, 4, 51⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 12, 86, 20, 32905, 125137⟩]⟩, 1, 21⟩,
  ⟨⟨169, ⟨22, 6, 0, 686, 2, 16, 9, 851968⟩, 22, 21, 4, 51⟩,
    ⟨22, 9, 465, [⟨6, 9, 469, 27, 1536144, 307⟩, ⟨4, 12, 86, 20, 263266, 8072⟩, ⟨4, 16, 150, 15, 66283, 23074⟩]⟩, 4, 21⟩,
  ⟨⟨171, ⟨22, 6, 0, 686, 2, 16, 9, 851968⟩, 22, 21, 4, 51⟩,
    ⟨22, 9, 465, [⟨6, 7, 471, 34, 754850, 289⟩, ⟨4, 11, 85, 22, 186053, 6623⟩, ⟨4, 15, 150, 16, 46835, 18807⟩]⟩, 4, 21⟩]

/-- The outer systems of trees. -/
def tree : List OuterSystem := [
  ⟨⟨157, ⟨18, 6, 0, 46, 1, 12, 8, 36864⟩, 18, 17, 1, 55⟩,
    ⟨18, 8, 401, [⟨6, 13, 218, 18, 390907, 853⟩, ⟨4, 17, 87, 14, 93260, 469738⟩]⟩, 1, 0⟩,
  ⟨⟨159, ⟨18, 6, 0, 46, 1, 12, 8, 36864⟩, 18, 17, 1, 55⟩,
    ⟨18, 8, 401, [⟨6, 10, 342, 24, 133470, 884⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩, 1, 0⟩,
  ⟨⟨161, ⟨19, 6, 0, 91, 1, 13, 8, 73728⟩, 19, 18, 1, 55⟩,
    ⟨19, 8, 401, [⟨6, 12, 215, 20, 549868, 665⟩, ⟨5, 17, 151, 14, 93825, 39845⟩]⟩, 2, 0⟩,
  ⟨⟨163, ⟨19, 6, 0, 91, 1, 13, 8, 73728⟩, 19, 18, 1, 55⟩,
    ⟨19, 8, 401, [⟨6, 9, 85, 27, 188325, 696⟩, ⟨5, 14, 272, 18, 33041, 122478⟩]⟩, 2, 0⟩,
  ⟨⟨165, ⟨20, 6, 0, 181, 1, 14, 8, 147456⟩, 20, 19, 1, 55⟩,
    ⟨20, 8, 401, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩, 4, 0⟩,
  ⟨⟨167, ⟨20, 6, 0, 181, 1, 14, 8, 147456⟩, 20, 19, 1, 55⟩,
    ⟨20, 8, 401, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 12, 86, 20, 32905, 125137⟩]⟩, 4, 0⟩,
  ⟨⟨173, ⟨18, 5, 0, 94, 1, 12, 9, 32768⟩, 18, 17, 1, 56⟩,
    ⟨18, 9, 465, [⟨6, 13, 218, 18, 390907, 853⟩, ⟨4, 17, 87, 14, 93260, 469738⟩]⟩, 1, 0⟩,
  ⟨⟨175, ⟨18, 5, 0, 94, 1, 12, 9, 32768⟩, 18, 17, 1, 56⟩,
    ⟨18, 9, 465, [⟨6, 10, 342, 24, 133470, 884⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩, 1, 0⟩,
  ⟨⟨177, ⟨19, 5, 0, 185, 1, 13, 9, 65536⟩, 19, 18, 1, 56⟩,
    ⟨19, 9, 465, [⟨6, 12, 215, 20, 549868, 665⟩, ⟨5, 17, 151, 14, 93825, 39845⟩]⟩, 2, 0⟩,
  ⟨⟨179, ⟨19, 5, 0, 185, 1, 13, 9, 65536⟩, 19, 18, 1, 56⟩,
    ⟨19, 9, 465, [⟨6, 9, 85, 27, 188325, 696⟩, ⟨5, 14, 272, 18, 33041, 122478⟩]⟩, 2, 0⟩,
  ⟨⟨181, ⟨20, 6, 0, 185, 1, 14, 9, 131072⟩, 20, 19, 1, 56⟩,
    ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩, 4, 0⟩,
  ⟨⟨183, ⟨20, 6, 0, 185, 1, 14, 9, 131072⟩, 20, 19, 1, 56⟩,
    ⟨20, 9, 465, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 12, 86, 20, 32905, 125137⟩]⟩, 4, 0⟩,
  ⟨⟨205, ⟨18, 5, 0, 95, 2, 12, 9, 28672⟩, 18, 17, 1, 57⟩,
    ⟨18, 9, 465, [⟨6, 13, 218, 18, 390907, 853⟩, ⟨4, 17, 87, 14, 93260, 469738⟩]⟩, 1, 0⟩,
  ⟨⟨207, ⟨18, 5, 0, 95, 2, 12, 9, 28672⟩, 18, 17, 1, 57⟩,
    ⟨18, 9, 465, [⟨6, 10, 342, 24, 133470, 884⟩, ⟨4, 14, 151, 17, 33099, 15048⟩]⟩, 1, 0⟩,
  ⟨⟨209, ⟨19, 6, 0, 94, 2, 13, 9, 57344⟩, 19, 18, 1, 57⟩,
    ⟨19, 9, 465, [⟨6, 13, 346, 18, 789557, 715⟩, ⟨5, 17, 151, 14, 93825, 39845⟩]⟩, 2, 0⟩,
  ⟨⟨211, ⟨19, 6, 0, 94, 2, 13, 9, 57344⟩, 19, 18, 1, 57⟩,
    ⟨19, 9, 465, [⟨6, 9, 85, 27, 188325, 696⟩, ⟨4, 13, 402, 19, 46672, 10686⟩]⟩, 2, 0⟩,
  ⟨⟨213, ⟨20, 6, 0, 186, 4, 14, 9, 114688⟩, 20, 19, 1, 57⟩,
    ⟨20, 9, 465, [⟨6, 11, 214, 22, 774219, 513⟩, ⟨5, 16, 86, 15, 131818, 71481⟩]⟩, 4, 0⟩,
  ⟨⟨215, ⟨20, 6, 0, 186, 4, 14, 9, 114688⟩, 20, 19, 1, 57⟩,
    ⟨20, 9, 465, [⟨6, 8, 342, 30, 265977, 522⟩, ⟨5, 12, 86, 20, 32905, 125137⟩]⟩, 4, 0⟩]

/-- All 40 systems. -/
def systems : List OuterSystem := ring ++ unregistered ++ tree

/-- **Rounds.** For any matrices and any statement that fits, each round of the check errs with at most 2^-142 whenever
the list of the first commitment holds no witness. -/
def RoundErrors : Prop :=
  ∀ c ∈ systems, c.pin.ly.mu = c.kind.mu ∧ c.pin.ly.sl = c.kind.sl ∧
    ∀ (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List K) (l : Lv) (rest : List Lv) (f : ℕ → ℕ → K),
      c.kind.levels = l :: rest → stmt.length ≤ 2 ^ c.pin.ly.sl → (∀ x t, c.pin.cols ≤ t → f x t = 0) →
      (∀ W ∈ Candidates cm c.pin.ly.mu l f, ¬ (c.pin.sys c.kind.gm Ms stmt).Witness W) →
      Doomed (ENNReal.ofReal ((1 / 2 ^ 142 : ℚ) : ℝ)) (fun _ => True)
        ((c.pin.sys c.kind.gm Ms stmt).check 5 cm (l :: rest) f)

/-- The count of rounds of a check. -/
def OuterSystem.runs (c : OuterSystem) : ℕ :=
  1 + (67 + 6 * c.pin.ly.fv + c.pin.ly.lf + (c.pin.ly.m + 2)) + Levels.openRounds c.kind.mu c.kind.levels
/-- **Counts.** A check has 200 to 241 rounds, and the bytes differ from each other and from those of the module digest. -/
def Counts : Prop := (∀ c ∈ systems, 200 ≤ c.runs ∧ c.runs ≤ 241) ∧
  (systems.map (·.pin.byte) ++ Mod.Systems.systems.map (·.pin.byte)).Nodup

/-- For each agreement at the first level: the multiplicity, the degree and the weighted degree of the interpolation, and
a multiplicity that is too low. -/
def choices : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (133470, 29, 943, 3868984, 27), (188325, 32, 735, 6026162, 30), (265977, 35, 567, 9307532, 32),
  (379079, 23, 531, 8713428, 21),
  (390907, 10, 949, 3895015, 8), (549868, 11, 735, 6031152, 9), (754850, 28, 322, 21132280, 25),
  (772707, 12, 565, 9269605, 11), (774219, 12, 565, 9269605, 10), (789557, 8, 769, 6304293, 7),
  (1076211, 20, 327, 21496628, 17), (1536144, 14, 328, 21503022, 13), (1538342, 14, 328, 21503022, 12)]

open Aggregate.Iop.Decoder in
/-- **The decoder.** At the first level of each system Koetter's routine solves the interpolation, the listed lower
multiplicity does not serve, and the count of products stays under 2^94.94 gates at 64 columns and 2^15 gates a product. -/
def Decoder : Prop :=
  ∀ c ∈ systems, ∃ l rest m B M low, c.kind.levels = l :: rest ∧ (l.A, m, B, M, low) ∈ choices ∧
    let N := rowsOf c.kind.mu l
    let D := degOf c.kind.mu l
    Ledger N D (l.A - 1) m B M ∧ Serves N D (l.A - 1) m B M ∧
    Solves (fun x : Fin N => cm x) D m B M (Koetter.koetter (fun x : Fin N => cm x) D m B M) ∧
    (1 ≤ low ∧ low < m ∧ ∀ B' M', ¬ Serves N D (l.A - 1) low B' M') ∧
    c.pin.cols ≤ 64 ∧ (64 * products N D (l.A - 1) m B M * 2 ^ 15) ^ 100 < 2 ^ 9494

/-- A fold of claims on a stack with 16 tables: its dimensions, its free column coordinates if it fixes any, and its
count of claims. -/
structure Fold where
  (MU M : ℕ) (Cz : Option ℕ) (J : ℕ)
/-- The folds: 6 k claims with the ring digest and for unregistered keys, five near category 3, and in a tree, on the
stack of the middle system, five in a wrap, four in a join and 2 k in an outer circuit. -/
def foldings : List Fold := (ring ++ unregistered).map (fun c => ⟨c.pin.MU, c.pin.M, some c.Cz, 6 * c.k⟩) ++
  [⟨20, 18, some 19, 5⟩, ⟨20, 19, some 19, 5⟩, ⟨20, 19, none, 5⟩, ⟨20, 19, none, 4⟩] ++
  tree.map fun c => ⟨20, 19, none, 2 * c.k⟩
/-- The fixed coordinates, and the others in the order of their rounds: columns, rows, then the last six, each downwards. -/
def Fold.fix (d : Fold) : Fin (d.MU + d.M + 6) → Option Bool := d.Cz.elim (fun _ => none) (ClaimFold.zOf d.MU d.M)
@[inherit_doc Fold.fix]
def Fold.order (d : Fold) : List (Fin (d.MU + d.M + 6)) :=
  let down (lo hi : ℕ) := (List.finRange (d.MU + d.M + 6)).reverse.filter fun k => lo ≤ k.val ∧ k.val < hi
  (down 0 d.MU ++ down d.MU (d.MU + d.M) ++ down (d.MU + d.M) (d.MU + d.M + 6)).filter fun k => d.fix k = none

open Aggregate.Iop.ClaimFold in
/-- **Folds.** Each fold has 42 to 45 rounds after its first coin. Over a field of 2^256 elements, if the points hold the
fixed coordinates and one claim on the table is false, each round errs with at most 2^-218. The coins come from the inner
hash, so this is a round error and no bound on a forger. -/
def Folds : Prop := ∀ d ∈ foldings, 42 ≤ d.order.length ∧ d.order.length ≤ 45 ∧
  ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (f : (Fin (d.MU + d.M + 6) → Bool) → E)
    (P : Fin d.J → Fin (d.MU + d.M + 6) → E) (v : Fin d.J → E), Fintype.card E = 2 ^ 256 → (∀ j, Held d.fix (P j)) →
    (∃ j, ¬ Holds (extension f) (P j, v j)) →
    Doomed ((1 : ENNReal) / 2 ^ 218) (Holds (extension f)) (foldTree d.order.toFinset d.fix d.order P v)

open Aggregate.Iop.Mod.Compiled Aggregate.Iop.CompileOuter in
/-- **The premise on rounds.** Each fair reading of these checks meets the rules of the compile lemma at 2^-142, with 241 rounds,
digests of 256 bits and 201,326,590 positions in trees, and the verifier's own reading on words is fair. The lemma's
other premise ties a check and an extractor to the game, and the proof of extraction shows it. -/
def Compiles : Prop := let cs := systems.map fun c => (c.pin, c.kind)
  (∀ (T : Sorts) (U : Type) [Fintype T.Val] [Fintype T.Y] [Nonempty T.Y] (G : Game (sorts T K)) (B : Build T U),
    Uniform G → Fair cs B → Rules (Iop.Mod.Compiled.game cs G B) { nums 241 with nb := 201326590 }) ∧
  ∀ N e e4 Ms len, (∀ b, ∀ kd ∈ Iop.Mod.Compiled.kindOf cs b, len b ≤ 2 ^ kd.sl) →
    Uniform (wordGame N e e4 Ms len) ∧ Fair cs (Iop.Mod.Compiled.wordBuild cs N e e4 Ms len)

end Aggregate.More
