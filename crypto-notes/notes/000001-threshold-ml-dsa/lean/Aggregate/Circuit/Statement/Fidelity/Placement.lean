import Aggregate.Outer.Statement.Verifier
/-! # Placing recorded circuit rows in the outer proof's matrices

This module relates a circuit, recorded as rows over variables, to the constraint system of section 5 of specs/aggregate-proof-system.md. A placement sends each
variable to a logical address, and each plain row, group of rows or
linear row to rows of the matrices. `Placed` asks that the matrices hold every recorded row at its place, that
addresses and indices stay in range, that each call of the permutation lie in a call bank of its class, and that each
AND slot lie in an AND bank. Under `Placed`, `PullBackStmt` claims that any witness gives an assignment of words to
variables that meets every recorded row, the relation of each call and each AND slot, and the statement's words. The
module does not require distinct variables to have distinct addresses, nor a row address to hold only one row. -/
open Aggregate.Iop.Keccak

open Finset

namespace Aggregate.Iop.Placement

/-- The kind number 0, for a variable that is a wire of the circuit, one word of the witness. The placement's `wire` map
sends its index to a logical address. -/
def kWire : ℕ := 0
/-- The kind number 1, for a variable that is a column of one call of the permutation. Index x names column x mod 64 of
call number x / 64. -/
def kUnit : ℕ := 1
/-- The kind number 2, for a variable that is a word of one AND slot. Index x names word x mod 4 of slot x / 4. `Meets`
requires word 2 to be the bitwise AND of words 0 and 1. -/
def kAnd : ℕ := 2
/-- The kind number 3, for a variable that is a word of the statement. Index `i` names statement word `i`. -/
def kStmt : ℕ := 3

/-- The kind of a variable `v`, which is v / 2^60 rounded down. The named kinds are `kWire`, `kUnit`, `kAnd` and `kStmt`.
For any other kind, `addr` takes the index itself as the logical address. -/
def kindOf (v : ℕ) : ℕ := v / 2 ^ 60
/-- The index of a variable `v` within its kind, which is v mod 2^60. -/
def lowOf (v : ℕ) : ℕ := v % 2 ^ 60

/-- The variable of kind `k` and index `x`, encoded as `k * 2^60 + x`. Kind 0 is a wire word, kind 1 a word of a unit,
kind 2 a word of an AND slot and kind 3 a statement word. `addr` reads any other kind as a raw address. -/
def var (k x : ℕ) : ℕ := k * 2 ^ 60 + x

/-- A linear form over variables, given as a list of pairs of a variable and its coefficient in `E4`. -/
abbrev Lc (E4 : Type) := List (ℕ × E4)

/-- A circuit as recorded rows. `plain` holds the rows a b = c, `groups` holds groups of 16 such rows whose products must
sum to the sum of their right sides, and `lins` holds the linear forms that must vanish. `units` lists the units that
ran, `unitA` says whether a unit takes lanes 17 to 24 of its input from its columns, and `nand` counts the AND slots. -/
structure Recorded (E4 : Type) where
  plain : List (Lc E4 × Lc E4 × Lc E4)
  groups : List (Fin 16 → Lc E4 × Lc E4 × Lc E4)
  lins : List (Lc E4)
  units : List ℕ
  unitA : ℕ → Bool
  nand : ℕ

/-- A placement of a recorded circuit in the witness and the matrices. `wire` gives the logical address of each wire,
`unit` the instance of each call of the permutation, and `and` the value 8 times the instance plus the position within
it for each AND slot. `row` gives the row address of each plain row, `group` the index xh of the 16 rows with xg = 1
that hold each group, and `lin` the row address of each linear row. -/
structure Placement where
  (wire unit and row group lin : ℕ → ℕ)

/-- The logical address of variable `v` under placement `p`, where `x` is its index `lowOf v`. A wire goes to `p.wire x`,
column c of call u goes to column c of instance `p.unit` u, and word j of AND slot s goes to column (a mod 8) + 8 j of
instance a / 8, where a is `p.and` s. Statement word `x` goes to top - 2^sl + x of the layout `ly`, as in item 4 of
the constraint system, and a variable of any other kind goes to `x`. -/
def addr (ly : Layout) (p : Placement) (v : ℕ) : ℕ :=
  let x := lowOf v
  if kindOf v = kWire then p.wire x
  else if kindOf v = kUnit then 64 * p.unit (x / 64) + x % 64
  else if kindOf v = kAnd then 64 * (p.and (x / 4) / 8) + p.and (x / 4) % 8 + 8 * (x % 4)
  else if kindOf v = kStmt then ly.top - 2 ^ ly.sl + x
  else x

/-- The entry that the linear form `l` puts at logical column `y` under placement `p`. It is the sum of the coefficients
of `l` on the variables whose address is `y`. -/
def at' (ly : Layout) (p : Placement) {E4 : Type} [AddCommMonoid E4] (l : Lc E4) (y : ℕ) : E4 :=
  ((l.filter fun t => addr ly p t.1 = y).map Prod.snd).sum

/-- The value of the linear form `l` under the assignment `σ`. It is the sum of each coefficient times the assigned word,
mapped from `K` into `E4`. -/
def eval {K E4 : Type} [Field K] [Field E4] [Algebra K E4] (σ : ℕ → K) (l : Lc E4) : E4 :=
  (l.map fun t => t.2 * algebraMap K E4 (σ t.1)).sum

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  [Algebra K E4]

/-- The placement `p` puts the recording `R` into the matrices of `S`. Every variable of the recorded rows has an address
below 2^mu. Each plain row sits in `M_0`, `M_1` and `M_2` at a row address below 2^m with bit 4 zero (xg = 0), each
group sits at the 16 rows with xg = 1 of an instance below 2^mi, and each linear row sits in `M_3` at a row address
below 2^m. Each unit number is below 2^54 and lies in a call bank below `nb`, whose index is at least `nn` exactly
when `unitA` holds. `nand` is at most 2^58, `sl` is at most 60, and each AND slot lies in a bank at least `nb` and
below `nb + na`. -/
def Placed (S : Sys K E E4) (R : Recorded E4) (p : Placement) : Prop :=
  (∀ l ∈ (R.plain.flatMap fun r => [r.1, r.2.1, r.2.2]) ++
      (R.groups.flatMap fun g => (List.finRange 16).flatMap fun r => [(g r).1, (g r).2.1, (g r).2.2]) ++
      R.lins, ∀ t ∈ l, addr S.ly p t.1 < 2 ^ S.ly.mu) ∧
  (∀ i (h : i < R.plain.length), p.row i < 2 ^ S.ly.m ∧ (p.row i).testBit 4 = false ∧
    ∀ y, S.Ms S.ty 0 (p.row i) y = at' S.ly p R.plain[i].1 y ∧
      S.Ms S.ty 1 (p.row i) y = at' S.ly p R.plain[i].2.1 y ∧
      S.Ms S.ty 2 (p.row i) y = at' S.ly p R.plain[i].2.2 y) ∧
  (∀ g (h : g < R.groups.length), p.group g < 2 ^ S.ly.mi ∧ ∀ r : Fin 16, ∀ y,
    S.Ms S.ty 0 (r + 16 + 32 * p.group g) y = at' S.ly p (R.groups[g] r).1 y ∧
      S.Ms S.ty 1 (r + 16 + 32 * p.group g) y = at' S.ly p (R.groups[g] r).2.1 y ∧
      S.Ms S.ty 2 (r + 16 + 32 * p.group g) y = at' S.ly p (R.groups[g] r).2.2 y) ∧
  (∀ i (h : i < R.lins.length), p.lin i < 2 ^ S.ly.m ∧
    ∀ y, S.Ms S.ty 3 (p.lin i) y = at' S.ly p R.lins[i] y) ∧
  (∀ u ∈ R.units, u < 2 ^ 54 ∧ p.unit u / 2 ^ S.ly.lu < S.ly.nb ∧
    (R.unitA u = true ↔ S.ly.nn ≤ p.unit u / 2 ^ S.ly.lu)) ∧
  (R.nand ≤ 2 ^ 58 ∧ S.ly.sl ≤ 60) ∧
  ∀ s < R.nand, S.ly.nb ≤ p.and s / 8 / 2 ^ S.ly.lu ∧ p.and s / 8 / 2 ^ S.ly.lu < S.ly.nb + S.ly.na

/-- The assignment that a witness table `W` gives to the variables. Each variable takes the word of `W` at the physical
position of its logical address under placement `p`. -/
def asg (S : Sys K E E4) (p : Placement) (W : ℕ → K) : ℕ → K := fun v => W (S.ly.phys (addr S.ly p v))

/-- The relation of one unit on its 64 words `col`. The input state has lanes below 16 from columns 0 to 15 and, if `a`
holds, lane l from 17 to 24 from column l - 1; otherwise lane 23 is column 22 and the other lanes are zero. Six rounds
give the state whose lane l is column 24 + l, and six more give lanes l below 7 in columns 49 + l and, if `a` holds,
lanes l from 17 on in columns 39 + l. -/
def UnitRel (β : Module.Basis (Fin 64) (ZMod 2) K) (a : Bool) (col : ℕ → K) : Prop :=
  let sIn : State (ZMod 2) := fun x y z =>
    if lane x y < 16 then bit β (col (lane x y)) z
    else if a = true ∧ 17 ≤ lane x y then bit β (col (lane x y - 1)) z
    else if lane x y = 23 then bit β (col 22) z else 0
  let mid : State (ZMod 2) := fun x y z => bit β (col (24 + lane x y)) z
  half 0 sIn = mid ∧ ∀ x y,
    (lane x y < 7 → half 1 mid x y = bit β (col (49 + lane x y))) ∧
    (a = true → 17 ≤ lane x y → half 1 mid x y = bit β (col (39 + lane x y)))

/-- The assignment `σ` meets the recording `R`, without reference to any address or matrix. `plain`, `groups` and `lins`
say that each plain row, each group sum and each linear row holds under `eval`, and `units` says that each listed unit
satisfies `UnitRel` on its 64 unit variables. `ands` says that the word of variable 4 s + 2 of each AND slot s is
bitwise the AND of those of 4 s and 4 s + 1, and `stmt` says that statement variable i holds word i of `stmt` (zero
past its end) for i below 2^sl. -/
structure Meets (β : Module.Basis (Fin 64) (ZMod 2) K) (R : Recorded E4) (sl : ℕ) (stmt : List K)
    (σ : ℕ → K) : Prop where
  plain : ∀ r ∈ R.plain, eval σ r.1 * eval σ r.2.1 = eval σ r.2.2
  groups : ∀ g ∈ R.groups,
    ∑ r : Fin 16, eval σ (g r).1 * eval σ (g r).2.1 = ∑ r : Fin 16, eval σ (g r).2.2
  lins : ∀ l ∈ R.lins, eval σ l = 0
  units : ∀ u ∈ R.units, UnitRel β (R.unitA u) fun c => σ (var kUnit (64 * u + c))
  ands : ∀ s < R.nand, ∀ z, bit β (σ (var kAnd (4 * s + 2))) z =
    bit β (σ (var kAnd (4 * s))) z * bit β (σ (var kAnd (4 * s + 1))) z
  stmt : ∀ i < 2 ^ sl, σ (var kStmt i) = stmt.getD i 0

/-- The pull-back claims that a witness of the outer relation gives an assignment that meets a placed recording. For every
system `S`, recording `R`, placement `p` and table `W`, if `Placed S R p` holds and `W` is a witness of `S`, then `asg
S p W` meets `R` with the statement of `S`. Here `asg` reads each variable's word from `W` at the physical address of
its logical address. -/
def PullBackStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
    [Algebra K E4] (S : Sys K E E4) (R : Recorded E4) (p : Placement) (W : ℕ → K),
    Placed S R p → S.Witness W → Meets S.β R S.ly.sl S.stmt (asg S p W)

end Aggregate.Iop.Placement
