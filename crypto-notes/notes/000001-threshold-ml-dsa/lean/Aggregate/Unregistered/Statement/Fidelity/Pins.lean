import Aggregate.Unregistered.Statement.Fidelity.Inner
import Aggregate.Unregistered.Statement.Fidelity.Open
import Aggregate.Unregistered.Statement.Fidelity.PinsDefs
import Aggregate.Unregistered.Statement.Fidelity.Rows
/-! # The circuit's numbers for unregistered keys agree with the pinned parameters

This module pairs the numbers that the outer circuit uses for each of the three size classes (nu = 6, 8 and 10) with
the pinned parameters and tables of the inner verifier. It defines the domains of the pair table's tree, the seven
words par and the words that start the inner transcript, as in sections 2 and 5 of specs/unregistered-keys.md. It then states that the circuit's numbers agree
with the pinned ones, in the forms that the theorems on fidelity
of the circuit take. The key vk of the inner verifier is not pinned here and comes from the circuit's numbers. -/
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Finset

namespace Aggregate.Iop.Fidelity.PinsTie.Any

open Aggregate.Iop.Fidelity.Pins.Any
open Aggregate.Iop.Inner.Any (pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.Inner.Any.Pin (Tabs tabs6 tabs8 tabs10)
open Aggregate.Iop.Fields (K E4)

/-- The data of one size class. The field `c` holds the numbers that the outer circuit uses for the class. The fields
`pins` and `tabs` hold the pinned parameters and the pinned tables of the inner verifier. -/
structure Row where
  c : Cls
  pins : Pins
  tabs : Tabs

/-- The three size classes for unregistered keys, in the order nu = 6, 8, 10. Each entry pairs the circuit's numbers with
the pinned parameters and tables of the same class. -/
def classes : List Row := [⟨c6, any6, tabs6⟩, ⟨c8, any8, tabs8⟩, ⟨c10, any10, tabs10⟩]

/-- The domains of the inner hash in the pair table's tree, with `n` for nu (section 2 of specs/unregistered-keys.md). Rows take `regLeaf n` = 0x9800a + 2^8 (n
mod 16), and nodes take `regNode n` = 0x9800b + 2^8 (n
mod 16). Every size class has `n` below 16, so the reduction changes nothing there. -/
def regLeaf (n : ℕ) : ℕ := 10 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18 * 2
@[inherit_doc regLeaf] def regNode (n : ℕ) : ℕ := 11 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18 * 2

/-- The seven words par = (nu, 512, t, gk, cap, 2, 1) of section 1 of specs/aggregate-inner-proof.md. The parameters `P`
give nu as `n`, t as `t`, gk as `gReg` and cap as `capLog`. -/
def par (P : Pins) : List ℕ := [P.n, 512, P.t, P.gReg, P.capLog, 2, 1]

namespace Row
variable (x : Row)

/-- The length of st in words, at the start of the inner transcript. It counts the first word, the 7 words of par, the 1 +
7 * 2^cap words of com, the count s and the 7 words of md. -/
def said : ℕ := 1 + 7 + (1 + 7 * 2 ^ x.pins.capLog) + 1 + 7

/-- The size class as a `Ran.Any.Class`, with the pinned parameters and tables and with `cols₁` as the sent columns of the
slot oracle. The words absorbed before com are vk, the length word `said` + 7 + 2928, the word 3 + 2^17 + 2^18 and
par, and the counts of pad words, digest words and salt words read from the proof are 7, 2928 and 4. Both tags are 1,
the pair table's tree takes the domains `regLeaf` and `regNode`, and the other trees take the domains 1 and 2. -/
def cls : Ran.Any.Class :=
  ⟨x.pins, x.tabs, cols₁, 1, x.c.vk ++ [x.said + 7 + 2928] ++ (3 + 2 ^ 17 + 2 ^ 18) :: par x.pins, 7, 2928, 4,
    1, regLeaf x.pins.n, regNode x.pins.n, 1, 2⟩

/-- The instance `Z` of the inner proof belongs to the size class `x`. Its parameters `Z.pins` are those of the class. Its
component `Z.M` is the one that `x.tabs.rm` builds from the class's tables and `Fields.β`, for some count `s`. -/
def Has (Z : Digested) : Prop := Z.pins = x.pins ∧ ∃ s, Z.M = x.tabs.rm β s

end Row

/-- The parameters and tables of `classes` form exactly the list `pinnedClasses`. For each class, every instance that
`pinnedInner` builds from its parameters and tables belongs to the class in the sense of `Row.Has`. So does every
instance built from `x.cls` by `head` and then `on`, for all arguments. -/
def HasStmt : Prop :=
  classes.map (fun x => (x.pins, x.tabs)) = Any.pinnedClasses ∧ ∀ x ∈ classes,
    (∀ ids l, x.Has (Any.pinnedInner (x.pins, x.tabs) ids l)) ∧
    ∀ clearAt s cl ρ a b, x.Has ((x.cls.head clearAt s cl).on ρ a b)

/-- The claim is for each size class `x` in `classes`, each stack `S` with `S.lty` equal to 4, and each `Z` with `x.Has
Z`. The circuit's numbers `x.c.top S` satisfy `Top.Any.Agree` with `x.cls` and `Z`, and `Rows.Any.Agree` with `Z`. The
shape `x.c.rows` is the one that `Rows.Any.shapeOf` computes from `Z.M` and the shape's own `kw0` and `kw1`. The size
`x.c.n` equals both `Z.M.n` and `Z.pins.n`, and `Z.pins.lr0` is 10. In each model `X` that reads every integer below
2^64 as `Fields.word` does, `Rows.Any.Words` holds for `Z.M`, `kw0` and `kw1`. -/
def AgreeStmt : Prop :=
  ∀ x ∈ classes, ∀ (S : Stack) (Z : Digested), S.lty = 4 → x.Has Z →
    Top.Any.Agree (x.c.top S) x.cls Z ∧ Rows.Any.Agree (x.c.top S) Z ∧
    x.c.rows = Rows.Any.shapeOf Z.M x.c.rows.kw0 x.c.rows.kw1 ∧
    (x.c.n = Z.M.n ∧ x.c.n = Z.pins.n ∧ Z.pins.lr0 = 10) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
      Rows.Any.Words X Z.M x.c.rows.kw0 x.c.rows.kw1

/-- The claim is for each size class `x` in `classes` and each `Z` with `x.Has Z` whose slot oracle sends the columns
`cols₁`. The circuit's schedule of the opening, `x.c.sched`, satisfies `Opening.Any.Sized` for `x.cls` and `Z`, which
ties its trees to those of the size class. It also satisfies `Opening.Fits` for the opening parameters of `Z`, with
the columns `Z.ids₁` in group 0 and the union of `Z.M.ids₂` and `Z.M.ids₃` in group 1. The second part holds in each
model `X` that reads every integer below 2^64 as `Fields.word` does. -/
def ScheduleStmt : Prop :=
  ∀ x ∈ classes, ∀ Z : Digested, x.Has Z → Z.ids₁ = cols₁ →
    Any.Sized x.c.sched x.cls Z ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
      Fits X x.c.sched (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃

/-- The claim is for each size class `x` in `classes` and each stack `S`, with `p` the circuit's numbers `x.c.top S` and
`c` equal to `x.cls`. The columns of `c` lie below 2^`kappa` for group 0, its tag, pad and count of salt words equal
those of `p`, and it has 2928 digest words. The key `p.vk` has 7 words, `p.pre` is the word 3 + 2^17 + 2^18 followed
by `par x.pins`, and `c.before` is `p.vk`, the length word computed from `p`, then `p.pre`. The tag is below 2^16 and
differs from 65534, the tag of the fold of claims. The circuit counts 1 + 7 * 2^cap words for com, and its descriptor
starts with (nu, 3, par). -/
def ClassStmt : Prop :=
  ∀ x ∈ classes, ∀ S : Stack,
    let p := x.c.top S
    let c := x.cls
    (c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) ∧ c.tag = p.tag ∧ c.pad = p.pad ∧ c.clear = 2928 ∧
      c.spare = p.saltWords ∧ p.vk.length = 7 ∧ p.pre = (3 + 2 ^ 17 + 2 ^ 18) :: par x.pins) ∧
    c.before = p.vk ++ [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 8 + p.pad + 2928] ++ p.pre ∧
    (c.tag < 2 ^ 16 ∧ c.tag ≠ 65534) ∧
    x.c.coms = 1 + 7 * 2 ^ x.pins.capLog ∧ x.c.descPre = x.pins.n :: 3 :: par x.pins

/-- The domains 1, 2, 0x1d, `regLeaf n` and `regNode n`, for every `n`, are below 2^24. They differ from 0x2a and 0x2b,
the domains of md and kd. If the opening words `cls.before` of two size classes, read as words of `K`, are both
prefixes of one list `w`, then the two classes are equal. -/
def ApartStmt : Prop :=
  (∀ a, (a = 1 ∨ a = 2 ∨ a = 0x1d ∨ ∃ n, a = regLeaf n ∨ a = regNode n) → a < 2 ^ 24 ∧ a ≠ 0x2a ∧ a ≠ 0x2b) ∧
  ∀ x ∈ classes, ∀ x' ∈ classes, ∀ w : List K, x.cls.before.map word <+: w →
    x'.cls.before.map word <+: w → x = x'

end Aggregate.Iop.Fidelity.PinsTie.Any
