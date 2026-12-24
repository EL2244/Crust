import Aggregate.Circuit.Statement.Fidelity.Bridge
import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Circuit.Statement.Fidelity.OuterParameters
import Aggregate.Circuit.Statement.Fidelity.RowMeaning
import Aggregate.Circuit.Statement.Fidelity.Whole
/-! # Build numbers of the inner proof's size classes

This module ties the numbers that the build prints for the three size classes of the inner proof with the ring digest
(nu = 8, 10 and 12, with 2,928 digest words) to their fixed parameters and tables. It fixes the 63 sent columns of the
slot oracle, the tags and domains of the inner hash, and the seven words `par` of section 1 of specs/aggregate-inner-proof.md. It counts the words of the
start's statement and its pad, both with a message digest (section 4 of that
specification) and on one message. It states that each size
class agrees with these numbers, that the tree domains lie below 2^24 and differ from
the domain of the message digest, and that the absorbed prefix in the form with a message digest determines the size
class. It also states that a system byte has a circuit for a form exactly if that form's table names it, and that this
circuit has the numbers of the byte. -/
open Aggregate.Iop.Compile Aggregate.Iop.FidelityBridge Aggregate.Iop.Fields Aggregate.Iop.Inner.Tables Aggregate.Iop.KeyLists

open Finset

namespace Aggregate.Iop.Fidelity.PinsTie

open Aggregate.Iop.Fidelity.Pins Aggregate.Iop.Fidelity.All Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

/-- The build's data for one size class of the inner proof. The field `c` holds the class's numbers as the build prints
them. The field `pins` holds the fixed parameters, and `tabs` holds the fixed tables. -/
structure Row where
  c : Pins.Cls
  pins : Pins
  tabs : Tabs

/-- The three size classes, for nu = 8, 10 and 12, in that order. Each entry holds the build's numbers for the class (with the module form's key as `vk`), the
inner proof's fixed parameters and the class's fixed tables. -/
def classes : List Row := [⟨c8, pins8, tabs8⟩, ⟨c10, pins10, tabs10⟩, ⟨c12, pins12, tabs12⟩]

/-- The sent columns of the oracle `O1`: all columns below 64 except column 55. Column 55 holds words 7,040 to 7,167 of
each slot, and none of these words is committed. -/
def ids₁ : Finset ℕ := (range 64).erase 55

/-- The tags and domains of the inner hash for the inner proof. The tree tag is 1, the row and node domains of an inner
proof's trees are 1 and 2, and the message digest's domain is 0x29. The row and node domains of a key table's tree are
10 + 2^8 (n mod 16) + 6 2^14 + 2^18 and the same with 11 in place of 10. -/
def doms : Shown.Doms :=
  ⟨1, 1, 2, 0x29, fun n => 10 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18,
    fun n => 11 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18⟩

/-- The seven words `par` of a size class, as in section 1 of specs/aggregate-inner-proof.md: (nu, 512, t, gk, cap, 2,
1). The parameters `P` give nu, t, gk and cap. The words 512, 2 and 1 are constants. -/
def par (P : Pins) : List ℕ := [P.n, 512, P.t, P.gReg, P.capLog, 2, 1]

namespace Row
variable (x : Row)

/-- The number of words of the statement `st` before the pad, as in section 4 of specs/aggregate-inner-proof.md. It
counts the mode word, the seven words of `par`, the 1 + 7 2^cap words of `com`, the 2^nu / 64 bitmap words and the
word `s`. When `each` holds, it also counts the seven words of the message digest `md`. -/
def said (each : Bool) : ℕ :=
  1 + 7 + (1 + 7 * 2 ^ x.pins.capLog) + 2 ^ x.pins.n / 64 + 1 + if each then 7 else 0

/-- The number of zero words that follow the statement `st`, as in section 4 of specs/aggregate-inner-proof.md. When
`each` holds, it equals (16 - (8 + w) mod 16) mod 16, where w is `said each`. When `each` is false, 27 further words
enter the sum, and it equals (16 - (35 + w) mod 16) mod 16. -/
def pad (each : Bool) : ℕ := (16 - (7 + (if each then 0 else 27) + 1 + x.said each) % 16) % 16

/-- The size class as a `Ran.Class`, with its parameters and tables, the sent columns `ids₁` of `O1`, the transcript tag
1, the pad `pad each`, 2,928 digest words and 4 salt words. Its field `before` holds the words absorbed before `com`
in the form with a message digest: `vk`, the length word `said true` + `pad true` + 2,928, the mode word 3 + 2^17 and
`par`, whatever the value of `each`. It also holds the tree tag `doms.tag` and the row and node domains of the key
table's tree and of the inner proof's trees. -/
def cls (each : Bool) : Ran.Class :=
  ⟨x.pins, x.tabs, ids₁, 1,
    x.c.vk ++ [x.said true + x.pad true + 2928] ++ (3 + 2 ^ 17) :: par x.pins, x.pad each, 2928, 4,
    doms.tag, doms.regLeaf x.pins.n, doms.regNode x.pins.n, doms.leaf, doms.node⟩

/-- `Z` belongs to the size class `x`. Its parameters are those of `x`, and its tables are the tables of `x` instantiated,
through `rm`, at some bitmap `bm` and count `s`. -/
def Has (Z : Statement) : Prop := Z.pins = x.pins ∧ ∃ bm s, Z.M = x.tabs.rm β bm s

end Row

/-- The parameters and tables of `classes` are exactly the fixed classes `pinnedClasses`. For each class, every statement
that `pinnedInner` builds from it, for any `ids`, `l`, `s` and `msg`, belongs to it. So does every statement that the
class's `head` builds in either form from any clear offsets, bitmap, count and clear items, once it is placed by `on`
at any `ρ` and `R`. -/
def HasStmt : Prop :=
  classes.map (fun x => (x.pins, x.tabs)) = pinnedClasses ∧ ∀ x ∈ classes,
    (∀ ids l s msg, x.Has (pinnedInner (x.pins, x.tabs) ids l s msg)) ∧
    ∀ each clearAt bm s cl ρ R, x.Has (((x.cls each).head clearAt bm s cl).on ρ R)

/-- Take any class, either form, any stack `S` with four table coordinates, and any `Z` of the class. Then the class's
top-level numbers agree with `cls` and with `Z`, and the row machine agrees with `Z`. The row shape is the one that
`Z`'s tables and the class's `Kw` words give, and the class's nu equals that of `Z`'s tables and parameters, with
`lr0` = 7. In every field over `K` whose model reads each word below 2^64 as `Fields.word` does, `Rows.Words` holds
for `Z`'s tables and the `Kw` words. -/
def AgreeStmt : Prop :=
  ∀ x ∈ classes, ∀ (each : Bool) (S : Stack) (Z : Statement), S.lty = 4 → x.Has Z →
    Top.Agree (x.c.top each S) (x.cls each) Z ∧ Rows.Agree (x.c.top each S) Z ∧
    x.c.rows = Rows.shapeOf Z.M x.c.rows.kw0 x.c.rows.kw1 ∧
    (x.c.n = Z.M.n ∧ x.c.n = Z.pins.n ∧ Z.pins.lr0 = 7) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = word n) →
      Rows.Words X Z.M x.c.rows.kw0 x.c.rows.kw1

/-- For each class, each form and each stack, `cls` agrees with the top-level numbers: the sent columns lie below 2^kappa,
and the tag, pad, salt words, 2928 digest words, a 7-word `vk` and the prefix (3 + 2^17) :: `par` all match. In the
form with `each` true, the absorbed prefix is `vk`, then the length word (the count of words of the statement, pad and
digest words), then that prefix. The tag is below 2^16 and differs from 65534, the tag of the fold of claims. The
schedule's group 0 columns, tree tag and row and node domains are those of `cls`. Each commitment `com` has 1 + 7 ·
2^cap words, and a shard's descriptor starts with nu, 3 and `par`. -/
def ClassStmt : Prop :=
  ∀ x ∈ classes, ∀ (each : Bool) (S : Stack),
    let p := x.c.top each S
    let c := x.cls each
    (c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) ∧ c.tag = p.tag ∧ c.pad = p.pad ∧ c.clear = 2928 ∧
      c.spare = p.saltWords ∧ p.vk.length = 7 ∧ p.pre = (3 + 2 ^ 17) :: par x.pins) ∧
    (each = true → c.before = p.vk ++
      [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 2 ^ p.n / 64 + 8 + p.pad + 2928] ++ p.pre) ∧
    (c.tag < 2 ^ 16 ∧ c.tag ≠ 65534) ∧
    (x.c.sched.g0.oracles.map List.toFinset = [c.ids₁] ∧ x.c.sched.tag = c.treeTag ∧
      x.c.sched.dl = c.leaf ∧ x.c.sched.dn = c.node) ∧
    x.c.coms = 1 + 7 * 2 ^ x.pins.capLog ∧ x.c.descPre = x.pins.n :: 3 :: par x.pins

/-- Each domain of the inner proof's trees and of the key table's trees is below 2^24 and differs from the message
digest's domain, which is also below 2^24. No word list begins with the absorbed prefixes of two different classes, so
the prefix fixes the class. -/
def ApartStmt : Prop :=
  (doms.msgList < 2 ^ 24 ∧ ∀ a, (a = doms.leaf ∨ a = doms.node ∨
    ∃ n, a = doms.regLeaf n ∨ a = doms.regNode n) → a < 2 ^ 24 ∧ a ≠ doms.msgList) ∧
  ∀ x ∈ classes, ∀ x' ∈ classes, ∀ w : List K, (x.cls true).before.map word <+: w →
    (x'.cls true).before.map word <+: w → x = x'

/-- The circuit `y` has the numbers of the system `b` in the form `X`: the pinned record of `b` lies in `pins` and carries
the byte of `b`, the stack of `y` has that record's sizes with 4 table coordinates, and `y.cz` and `y.c.n` are the CZ
and nu of `X.shape b`. The size class `y.c` is one of those in `classes`. The bounds `y.c.n` + 2 ≤ `y.cz` ≤ `y.S.mu`
and 18 ≤ `y.S.m` hold. -/
def Meets {Nw : ℕ} (X : KeyLists.Form Nw) (b : Compile.Cls) (y : All.Circuit) : Prop :=
  let P := CompileOuter.pinOf b
  P ∈ pins ∧ P.byte = b.val ∧ y.S = ⟨P.MU, P.M, P.lty⟩ ∧ y.S.lty = 4 ∧ y.cz = cz (X.shape b) ∧
    y.c.n = (X.shape b).ln ∧ (∃ x ∈ classes, y.c = x.c) ∧ y.c.n + 2 ≤ y.cz ∧ y.cz ≤ y.S.mu ∧ 18 ≤ y.S.m

/-- The claim holds for all `Nw`, all fixed data `F` and every system `b`. The table of `KeyLists.wide F` names the byte
of `b` exactly if `circuitOf` gives it a circuit with the flag false, and the table of `KeyLists.each F` names it
exactly if `circuitOf` gives it a circuit with the flag true. A circuit `y` with the flag false satisfies `Meets
(KeyLists.wide F) b y`, and `FidelityBridge.dims F b Z` equals `y.dims` for each `Z` with `Z.coms = y.c.coms` and
`Z.pre = y.c.descPre`. A circuit `y` with the flag true satisfies `Meets (KeyLists.each F) b y`, and `dimsOf F b
y.c.coms y.c.descPre` equals `y.dims`. -/
def CircuitStmt : Prop :=
  ∀ (Nw : ℕ) (F : Fixed Nw) (b : Compile.Cls),
    ((KeyLists.wide F).table.lookup b.val ≠ none ↔ ∃ y, circuitOf b.val = some (false, y)) ∧
    ((KeyLists.each F).table.lookup b.val ≠ none ↔ ∃ y, circuitOf b.val = some (true, y)) ∧
    (∀ y, circuitOf b.val = some (false, y) → Meets (KeyLists.wide F) b y ∧
      ∀ Z : FidelityBridge.Circuit, Z.coms = y.c.coms → Z.pre = y.c.descPre → dims F b Z = y.dims) ∧
    ∀ y, circuitOf b.val = some (true, y) → Meets (KeyLists.each F) b y ∧
      dimsOf F b y.c.coms y.c.descPre = y.dims

end Aggregate.Iop.Fidelity.PinsTie
