import NistP.Scalar.CombTerm
import NistP.Scalar.CombTest

/-!
# From combs as terms to schedules and back (definitions)

The theorems are in `CombScheduleThm`.
-/
namespace NistP
open Sched

namespace Comb

/-- The ones of `T` below place `t`, the lowest first. -/
def ones (T t : ℕ) : List ℕ := (List.range t).filter T.testBit

/-- The table has a top tooth, whose sign is applied after the table lookup. -/
def halved (sg : Bool) (T : ℕ) (c : ℤ) : Bool := sg && c == 0 && T != 0

/-- The table of an entry.  With an offset, the offset takes the place of the top tooth.  An unsigned table
holds multiples of half the base point: a digit `1` or `0` is `1 / 2 ± 1 / 2`. -/
def table (sg : Bool) (T : ℕ) (c : ℤ) : Table :=
  if halved sg T c then ⟨2 ^ T.log2, (ones T T.log2).map (2 ^ ·)⟩
  else ⟨if sg then c else T + 2 * c, (ones T (T.log2 + 1)).map (2 ^ ·)⟩

/-- The table lookup for column `j` in table `tab`. -/
def look (sg : Bool) (tab T j : ℕ) (c : ℤ) : Step :=
  if halved sg T c then .look tab (.bit (T.log2 + j)) ((ones T T.log2).map fun i => .bit (i + j))
  else .look tab .one ((ones T (T.log2 + 1)).map fun i => .bit (i + j))

def tableList (sg : Bool) : Comb → List Table
  | entry T _ c => [table sg T c]
  | dbl a => a.tableList sg
  | add a b | dblAdd a b _ | quadAdd a b => a.tableList sg ++ b.tableList sg
  | col r a b => r.tableList sg ++ a.tableList sg ++ b.tableList sg

/-- The number of steps. -/
def size : Comb → ℕ
  | entry .. => 1
  | dbl a => a.size + 1
  | add a b | dblAdd a b _ | quadAdd a b => a.size + b.size + 1
  | col r a b => r.size + a.size + b.size + 1

/-- The steps, the first of which defines register `i`; the last one gives the result. -/
def steps (sg : Bool) (tabs : List Table) : Comb → ℕ → List Step
  | entry T j c, _ => [look sg (tabs.idxOf (table sg T c)) T j c]
  | dbl a, i => a.steps sg tabs i ++ [.dbl (i + a.size - 1)]
  | add a b, i => a.steps sg tabs i ++ b.steps sg tabs (i + a.size) ++
      [.add (i + a.size - 1) (i + a.size + b.size - 1)]
  | dblAdd a b opp, i => a.steps sg tabs i ++ b.steps sg tabs (i + a.size) ++
      [.dblAdd (i + a.size - 1) (i + a.size + b.size - 1) opp]
  | quadAdd a b, i => a.steps sg tabs i ++ b.steps sg tabs (i + a.size) ++
      [.quadAdd (i + a.size - 1) (i + a.size + b.size - 1)]
  | col r a b, i => r.steps sg tabs i ++ a.steps sg tabs (i + r.size) ++
      b.steps sg tabs (i + r.size + a.size) ++
      [.col (i + r.size - 1) (i + r.size + a.size - 1) (i + r.size + a.size + b.size - 1)]

/-- The comb as a schedule.  Columns share their tables, but offsets of opposite sign get a table each. -/
def toSchedule (sg : Bool) (c : Comb) : Schedule :=
  ⟨(c.tableList sg).eraseDups, c.steps sg (c.tableList sg).eraseDups 0, c.size - 1⟩

/-- `A + B`, written as a column if it is `(U + R) + (V + R)`. -/
def joinSums : Comb → Comb → Comb
  | add u r, add v r' => if r = r' then col r u v else add (add u r) (add v r')
  | a, b => add a b

/-- The tables hold multiples of the base point divided by this number. -/
def unit (sg : Bool) : ℕ := if sg then 1 else 2

end Comb

namespace Sched

/-- The teeth that are read from bits, as a mask `T`, and the sum of the others.  A tooth that is read from
bit `p` has to be `u 2 ^ (p + e - j)`, with the sign `σ`. -/
def teethMask (u e : ℕ) (σ : Bool) (j : ℕ) : List ℤ → List Sel → Option (ℕ × ℤ)
  | c :: cs, s :: ss =>
    match teethMask u e σ j cs ss with
    | none => none
    | some (T, d) =>
      match s with
      | .one => some (T, c + d)
      | .zero => some (T, -c + d)
      | .bit p =>
        if j ≤ p + e ∧ c = sgn σ * u * 2 ^ (p + e - j) ∧ 2 ^ (p + e - j) &&& T = 0 then
          some (2 ^ (p + e - j) + T, d) else none
      | .nbit p =>
        if j ≤ p + e ∧ -c = sgn σ * u * 2 ^ (p + e - j) ∧ 2 ^ (p + e - j) &&& T = 0 then
          some (2 ^ (p + e - j) + T, d) else none
  | _, _ => some (0, 0)

/-- Sign and column, as the first tooth that is read from a bit suggests them. -/
def guessColumn (u e : ℕ) : List ℤ → List Sel → Bool × ℕ
  | c :: _, .bit p :: _ => (c < 0, p + e + 1 - bitLen (c.natAbs / u))
  | c :: _, .nbit p :: _ => (0 < c, p + e + 1 - bitLen (c.natAbs / u))
  | _ :: cs, _ :: ss => guessColumn u e cs ss
  | _, _ => (false, 0)

/-- The term of register `i`, and whether the register holds its negative. -/
def termAt (env : List (Bool × Comb)) (len i : ℕ) : Option (Bool × Comb) :=
  if i < len then env[len - 1 - i]? else none

/-- The term that a step makes, and its operands; `v` is the inverse of `u` modulo the order. -/
def Step.term (u v e : ℕ) (tables : List Table) (env : List (Bool × Comb)) (len : ℕ) :
    Step → Option ((Bool × Comb) × List ℕ)
  | .look tab top low =>
    let T := tables.getD tab default
    if tab < tables.length ∧ low.length = T.low.length then
      match guessColumn u e (T.top :: T.low) (top :: low) with
      | (σ, j) => forceNat j fun j =>
        match teethMask u e σ j (T.top :: T.low) (top :: low) with
        | none => none
        | some (M, d) => forceNat M fun M => forceInt (sgn σ * d * v) fun d =>
          some ((σ, .entry M j d), [])
    else none
  | .neg a =>
    match termAt env len a with
    | some (σ, a') => test σ (fun _ => some ((false, a'), [a])) fun _ => some ((true, a'), [a])
    | none => none
  | .dbl a =>
    match termAt env len a with
    | some (σ, a') => some ((σ, .dbl a'), [a])
    | none => none
  | .add a b false =>
    match termAt env len a, termAt env len b with
    | some (σ, a'), some (τ, b') => if σ = τ then some ((σ, a'.joinSums b'), [a, b]) else none
    | _, _ => none
  | .dblAdd a b opp false =>
    match termAt env len a, termAt env len b with
    | some (σ, a'), some (τ, b') => if σ = τ then some ((σ, .dblAdd a' b' opp), [a, b]) else none
    | _, _ => none
  | s@(.lin [(_, a), (_, b)] _) =>
    match termAt env len a, termAt env len b with
    | some (σ, a'), some (τ, b') =>
      if σ = τ ∧ s = .quadAdd a b then some ((σ, .quadAdd a' b'), [a, b]) else none
    | _, _ => none
  | .col r a b false =>
    match termAt env len r, termAt env len a, termAt env len b with
    | some (ρ, r'), some (σ, a'), some (τ, b') =>
      if ρ = σ ∧ σ = τ then some ((σ, .col r' a' b'), [r, a, b]) else none
    | _, _, _ => none
  | _ => none

/-- The terms of all registers; `free` marks the registers that no step has used yet. -/
def terms (u v e : ℕ) (tables : List Table) :
    List Step → List (Bool × Comb) → ℕ → ℕ → Option (List (Bool × Comb) × ℕ × ℕ)
  | [], env, len, free => some (env, len, free)
  | s :: ss, env, len, free =>
    match s.term u v e tables env len with
    | none => none
    | some (t, ops) =>
      forceNat (ops.foldl (fun m i => m ^^^ (m &&& 1 <<< i)) free ||| 1 <<< len) fun free =>
      forceNat (len + 1) fun len' => terms u v e tables ss (t :: env) len' free

/-- The schedule as a term, and whether its result is the negative of the term's value.  The tables hold
multiples of the base point divided by `u`, whose inverse modulo `n` is `v`; bit `p` is place `p + e`.
Every register but the result is used. -/
def Schedule.toComb (S : Schedule) (n : ℕ) (u v e : ℕ) : Option (Bool × Comb) :=
  if u * v % n = 1 then
    match terms u v e S.tables S.steps [] 0 0 with
    | some (env, len, free) => if free = 1 <<< S.out then termAt env len S.out else none
    | none => none
  else none

/-- The schedule is a well-formed comb on the places `e` to `L + e - 1`. -/
def Schedule.isTerm (S : Schedule) (n u v e L : ℕ) : Bool :=
  (S.toComb n u v e).any fun t => t.2.wf && t.2.column == 0 && t.2.places == (2 ^ L - 1) <<< e

end Sched
end NistP
