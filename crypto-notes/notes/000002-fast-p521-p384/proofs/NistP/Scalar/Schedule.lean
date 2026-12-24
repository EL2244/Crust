/-!
# Schedules: straight-line programs of group operations on multiples of one point

A scalar multiplication with incomplete addition formulas is right only if no step meets a pair of
points that its formula excludes.  A *schedule* says which points are added in which order: its
leaves are table entries chosen by bits of a number `x` (the recoded scalar), its steps are group
operations, each with the list of relations between its operands that must not hold.
`NistP.Scalar.ScheduleCheck` is a sound test of this for all `x` of an interval; it may give up.

This file imports nothing; all definitions are computable.
-/
namespace NistP.Sched

/-- Where the sign of a tooth comes from: a bit of `x`, its complement, or a constant. -/
inductive Sel where
  | bit (p : Nat)
  | nbit (p : Nat)
  | one
  | zero
  deriving Repr, DecidableEq, Inhabited

/-- `true` stands for the sign `+`, `false` for `-`. -/
def Sel.eval (x : Nat) : Sel → Bool
  | .bit p => x.testBit p
  | .nbit p => !x.testBit p
  | .one => true
  | .zero => false

/-- A table of `2 ^ low.length` multiples of the base point: `top ± low₀ ± low₁ ± ..`. -/
structure Table where
  top : Int
  low : List Int
  deriving Repr, DecidableEq, Inhabited

/-- `± c₀ ± c₁ ± ..` with `+` where the bit of `i` is set. -/
def signedSum : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, i => (if i % 2 = 1 then c else -c) + signedSum cs (i / 2)

/-- The multiple that entry `i` of the table holds. -/
def Table.entry (T : Table) (i : Nat) : Int := T.top + signedSum T.low i

/-- The index of a table lookup: bit `j` is set if tooth `j` has the sign `s` of the top tooth. -/
def index (x : Nat) (s : Bool) : List Sel → Nat
  | [] => 0
  | b :: bs => (if b.eval x = s then 1 else 0) + 2 * index x s bs

/-- An integer combination of registers. -/
abbrev Lin := List (Int × Nat)

/-- A step defines the next register.  Where a step has an argument `z`, `z = true` allows its result
to be the point at infinity; that suits the last step, if its formula returns that point then. -/
inductive Step where
  /-- the entry of table `tab` for the signs of the teeth, negated if the top tooth is `-` -/
  | look (tab : Nat) (top : Sel) (low : List Sel)
  /-- `-A` -/
  | neg (a : Nat)
  /-- `2 A` -/
  | dbl (a : Nat)
  /-- `A + B` by the chord -/
  | add (a b : Nat) (z : Bool := false)
  /-- `A - B` by the chord -/
  | sub (a b : Nat) (z : Bool := false)
  /-- `2 R + T` as `(R + T) + R`, or, if `opp = true`, by a formula that is right for `T = -R` too -/
  | dblAdd (r t : Nat) (opp : Bool := false) (z : Bool := false)
  /-- `(A + B) + C` by two chords -/
  | add3 (a b c : Nat) (z : Bool := false)
  /-- `2 R + A + B` as `(R + A) + (R + B)` -/
  | col (r a b : Nat) (z : Bool := false)
  /-- any combination of registers, with any list of combinations that must not vanish -/
  | lin (out : Lin) (forbid : List Lin)
  deriving Repr, DecidableEq, Inhabited

/-- The result of a step other than a table lookup. -/
def Step.out : Step → Lin
  | .look .. => []
  | .neg a => [(-1, a)]
  | .dbl a => [(2, a)]
  | .add a b _ => [(1, a), (1, b)]
  | .sub a b _ => [(1, a), (-1, b)]
  | .dblAdd r t _ _ => [(2, r), (1, t)]
  | .add3 a b c _ => [(1, a), (1, b), (1, c)]
  | .col r a b _ => [(2, r), (1, a), (1, b)]
  | .lin o _ => o

/-- Whether the result may be the point at infinity. -/
def Step.mayVanish : Step → Bool
  | .look .. | .dbl _ => false
  | .neg _ | .lin .. => true
  | .add _ _ z | .sub _ _ z | .dblAdd _ _ _ z | .add3 _ _ _ z | .col _ _ _ z => z

/-- The combinations of operands, besides the result, that must not vanish. -/
def Step.forbid : Step → List Lin
  | .look .. | .neg _ | .dbl _ => []
  | .add a b _ => [[(1, a)], [(1, b)], [(1, a), (-1, b)]]
  | .sub a b _ => [[(1, a)], [(1, b)], [(1, a), (1, b)]]
  | .dblAdd r t opp _ =>
    [[(1, r)], [(1, t)], [(1, r), (-1, t)]] ++ if opp then [] else [[(1, r), (1, t)]]
  | .add3 a b c _ =>
    [[(1, a)], [(1, b)], [(1, c)], [(1, a), (-1, b)], [(1, a), (1, b)], [(1, a), (1, b), (-1, c)]]
  | .col r a b _ =>
    [[(1, r)], [(1, a)], [(1, b)], [(1, r), (-1, a)], [(1, r), (1, a)], [(1, r), (-1, b)],
      [(1, r), (1, b)], [(1, a), (-1, b)]]
  | .lin _ f => f

/-- Tables, steps (step `i` defines register `i`), and the register that holds the result. -/
structure Schedule where
  tables : List Table
  steps : List Step
  out : Nat
  deriving Repr, DecidableEq, Inhabited

section Group
universe u
variable {A : Type u} [Add A] [Neg A] [Zero A] [SMul Int A]

/-- A register that does not exist counts as the point at infinity (`Schedule.wf` excludes this). -/
def Lin.eval (env : List A) : Lin → A
  | [] => 0
  | (c, i) :: l => c • env.getD i 0 + Lin.eval env l

/-- The value of a step; `T tab i` is the point stored as entry `i` of table `tab`. -/
def Step.eval (T : Nat → Nat → A) (x : Nat) (env : List A) : Step → A
  | .look tab top low =>
    let s := top.eval x
    let e := T tab (index x s low)
    if s then e else -e
  | s => Lin.eval env s.out

/-- The step is not exceptional. -/
def Step.Ok (T : Nat → Nat → A) (x : Nat) (env : List A) (s : Step) : Prop :=
  (∀ l ∈ s.forbid, Lin.eval env l ≠ 0) ∧ (s.mayVanish = false → s.eval T x env ≠ 0)

/-- The registers after the steps have run. -/
def run (T : Nat → Nat → A) (x : Nat) (env : List A) : List Step → List A
  | [] => env
  | s :: ss => run T x (env ++ [s.eval T x env]) ss

/-- No step is exceptional. -/
def Safe (T : Nat → Nat → A) (x : Nat) (env : List A) : List Step → Prop
  | [] => True
  | s :: ss => s.Ok T x env ∧ Safe T x (env ++ [s.eval T x env]) ss

/-- The stored points are the multiples of `H` that the schedule's tables name. -/
def Schedule.TablesOk (S : Schedule) (H : A) (T : Nat → Nat → A) : Prop :=
  ∀ tab, tab < S.tables.length → ∀ i, i < 2 ^ (S.tables.getD tab default).low.length →
    T tab i = (S.tables.getD tab default).entry i • H

/-- The point that the schedule computes for the bits of `x`. -/
def Schedule.result (S : Schedule) (T : Nat → Nat → A) (x : Nat) : A :=
  (run T x [] S.steps).getD S.out 0

/-- No step of the schedule is exceptional for the bits of `x`. -/
def Schedule.Safe (S : Schedule) (T : Nat → Nat → A) (x : Nat) : Prop :=
  Sched.Safe T x [] S.steps

end Group
end NistP.Sched
