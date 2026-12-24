import Aggregate.Inner.Statement.VerifierBase
import Aggregate.Unregistered.Statement.Inner.Bool
import Aggregate.Unregistered.Statement.Inner.Front
import Aggregate.Unregistered.Statement.Inner.Lines
import Aggregate.Unregistered.Statement.Inner.Link
import Aggregate.Unregistered.Statement.Inner.Machine
import Aggregate.Unregistered.Statement.Inner.Open
import Aggregate.Unregistered.Statement.Inner.Step
/-! # The inner proof for unregistered keys, as a whole

This module assembles the inner verifier for unregistered keys from its parts, over the fields `K` and `E4` and at the
three size classes nu = 6, 8 and 10. It follows section 5 of specs/unregistered-keys.md. It states the
round-by-round soundness of this verifier at the error 2^-218, and a control at 2^-24. It also states that the
decoding list of a committed slot oracle holds the committed table. -/
open Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc AllHold)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

open Aggregate.Iop.Fields (K E4)

/-- A size class together with one statement of the inner relation for unregistered keys. `pins` holds the numbers of the
size class, `M` the shape and the wirings of the arithmetic table, and `ids₁` the numbers of the sent columns of the
slot oracle O1. `l` holds the matrices of the slots, the list of records and the digest words. -/
structure Digested where
  pins : Pins
  M : Rm K
  ids₁ : Finset ℕ
  l : Unregistered.KOk.KInner

namespace Digested
variable (S : Digested)

/-- The parameters that the ring check takes from the size class. They are nu, the count of queries to the committed table
of matrices, the height of its cap, and the six grinding values `gW`, `gR`, `gSlot`, `gPhi`, `gReg` and `gRound`. -/
def front : FrontPins :=
  ⟨S.pins.n, S.pins.t, S.pins.capLog, S.pins.gW, S.pins.gR, S.pins.gSlot, S.pins.gPhi, S.pins.gReg, S.pins.gRound⟩

/-- The data of the Boolean half (section 8 of specs/aggregate-inner-proof.md). The constants are X, the word
0x033ce8beddc8a656 for the root al, the Cantor basis elements cb_8, cb_16 and cb_32, and Y. The count s of the
statement, the circuit `fullCirc` and the zero function follow. -/
noncomputable def bool8 : Bool8 K E4 :=
  ⟨xK, word 0x033ce8beddc8a656, cb 8, cb 16, cb 32, Y, S.l.s, fullCirc, fun _ _ => 0⟩

/-- The five tables on which the six leaving claims lie, with their row bits `rb` and column bits `cb`. Table 0 is
`wideTable`, which holds both circuits. Tables 1 to 3 are 1 where the wiring gamma, beta or alpha has entry y at the
place that row x names, table 4 is 1 where `omegaAt` sends x to y, and these four tables are 0 elsewhere. -/
noncomputable def data : Data E4 where
  rb := ![20, S.M.lmc + 5, S.M.lc + 4, S.M.lc + 4, 12]
  cb := ![21, S.M.lc, S.M.lv1, S.M.l3 + 1, 10]
  tab := ![wideTable E4,
    fun x y => if S.M.gamma (32 * (S.M.mc + x % 2 ^ S.M.lmc) + x / 2 ^ S.M.lmc) = some y then 1 else 0,
    fun x y => if S.M.beta (16 * (x % 2 ^ S.M.lc) + x / 2 ^ S.M.lc) = some y then 1 else 0,
    fun x y => if S.M.alpha (16 * (x % 2 ^ S.M.lc) + x / 2 ^ S.M.lc) = some y then 1 else 0,
    fun x y => if omegaAt x = some y then 1 else 0]

/-- Reads a table `a` of the slot oracle O1 as slots of 64-bit words. It uses the basis `Fields.β` and the sizes `n` and
`lr0` of the size class. -/
noncomputable def slotsOf (a : Tab K) : ℕ → ℕ → BitVec 64 := slots Fields.β S.pins.n S.pins.lr0 a

/-- The parts of the inner verifier for this size class and statement: the sizes, the columns of the three oracles, the
tables, the round listings and the predicates of the analysis. `Good` says that the slots of a table that meets `On`
are good for the statement. `Ring` asks for the ring equations and the digest equations, `Tie` for the digest words,
`Pub` for the record words and the copies, and `Circuit` for the circuits of the slots. -/
noncomputable def parts : Parts K E4 where
  β := Fields.β
  cm := cm
  n := S.pins.n
  lr0 := S.pins.lr0
  g₀ := S.pins.g₀
  g₁ := S.pins.g₁
  ids₁ := S.ids₁
  ids₂ := S.M.ids₂
  ids₃ := S.M.ids₃
  data := S.data
  frontA := frontA S.front
  frontB := frontB Fields.β S.front S.l
  machine := S.M.machine (XLink.xlink S.pins.n S.pins.g₁)
  link1 := link1 Fields.β S.l
  link3 := link3 (algebraMap K E4 xK) S.l S.pins.n
  boolean := boolean S.bool8 S.pins.n S.pins.lr0
  opening := Open.opening Fields.β cm (S.pins.toOpen S.ids₁ (S.M.ids₂ ∪ S.M.ids₃))
  Good a := On S.pins.g₀ S.ids₁ a → S.l.Good (S.slotsOf a)
  Ring a := RingRows S.l (S.slotsOf a) ∧ Digest S.l (S.slotsOf a)
  Tie a := Clear S.l (S.slotsOf a)
  Pub a := AllHold S.pins.n (rowsOf S.l) (S.slotsOf a)
  Circuit := Circuit Fields.β S.pins.n S.pins.lr0 S.l.s
  Middle := Middle Fields.β S.l S.pins.n S.pins.lr0
  Checks := Checks Fields.β S.pins.n S.pins.lr0 S.M.hc S.pins.t S.l.s
  Rows := S.M.Rows

/-- The conditions under which the size class, the arithmetic table and the statement agree. `pin` says that the size
class is `any6`, `any8` or `any10`, `ok` that the shape passes its tests, `sizes` and `lines` that the shape has the
basis `Fields.β` and the sizes and nonce bits of the size class (with `hc` + 1 the row bits of group 1, and `lck` =
2), and `items` fixes the count and the lengths of the clear items of the ring check. `count` says that the shape
reads the count s of the statement and that 16 < s <= 2^nu, and `cols` that the column numbers of O1 lie below 2^kappa
for group 0. -/
structure Fits : Prop where
  pin : S.pins ∈ [any6, any8, any10]
  ok : S.M.Ok
  sizes : S.M.β = Fields.β ∧ S.M.n = S.pins.n ∧ S.M.lr0 = S.pins.lr0 ∧ S.M.hc + 1 = S.pins.g₁.logMsg ∧
    S.M.kappa = S.pins.g₁.kappa
  lines : S.M.KB = S.pins.kb ∧ S.M.grind = S.pins.gR0 ∧ S.M.lr = S.pins.lr ∧ S.M.lclear = S.pins.lclear ∧ S.M.lck = 2
  items : S.M.nItems = nItems S.pins.n S.pins.t ∧ S.M.len = itemLen S.pins.n S.pins.t
  count : S.M.s = S.l.s ∧ 16 < S.l.s ∧ S.l.s ≤ 2 ^ S.pins.n
  cols : S.ids₁ ⊆ range (2 ^ S.pins.g₀.kappa)

/-- The list of candidate witnesses for the committed word `f₁` of the slot oracle O1. It is the decoding list of `f₁`
under the code of group 0 on the columns `ids₁`. -/
def list (f₁ : Tab K) : Set (Tab K) := listAt cm S.pins.g₀ S.ids₁ f₁

end Digested

/-- Round-by-round soundness of the inner proof for unregistered keys. Take any `S` that meets `Fits` and whose arithmetic
table meets `Means` for the count of queries of the size class. Take any committed word `f₁` such that no table in its
list of candidate witnesses has good slots. Then the verifier starts in a doomed state, and each round leaves the
doomed states with chance at most 2^-218. At a doomed end the verifier refuses or leaves a claim that is false on
`S.data`. -/
def BaseStmt : Prop :=
  ∀ (S : Digested) (f₁ : Tab K), S.Fits → S.M.Means S.pins.t → (∀ a ∈ S.list f₁, ¬ S.l.Good (S.slotsOf a)) →
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ c ∈ out, c.Holds S.data) (S.parts.tree f₁)

/-- The extractor succeeds on an honest commitment of the slot oracle O1. Let `S` meet `Fits`, let the table `a` meet `On`
for group 0 and the columns `S.ids₁`, and let the word `f₁` commit to `a` in the sense of `Commits`. Then `a` lies in
the list of candidate witnesses `S.list f₁`. If `a` also meets the ring and digest rows (`Ring`), the digest words
(`Tie`), the public words with their copies (`Pub`) and the circuits (`Circuit`), then its slots are `Good` for the
statement `S.l`. The statement does not claim that valid signatures give such a table. -/
def BaseExtStmt : Prop :=
  ∀ (S : Digested) (a f₁ : Tab K), S.Fits → On S.pins.g₀ S.ids₁ a → Commits cm S.pins.g₀ S.ids₁ a f₁ →
    a ∈ S.list f₁ ∧
      (S.parts.Ring a → S.parts.Tie a → S.parts.Pub a → S.parts.Circuit a → S.l.Good (S.slotsOf a))

/-- The control for `BaseStmt`. Take any `S` that meets `Fits` and whose arithmetic table meets `Solves`, and a nonzero
table `a` that meets `On` and that the word `f₁` commits to. Assume that `a` meets `Circuit`, `Ring`, `Tie` and `Pub`,
and that its slots meet `Filled`. Then the verifier is not doomed at the error 2^-24. So some prover passes each round
with chance above 2^-24 and leaves only claims that are true on `S.data`. -/
def BaseLiveStmt : Prop :=
  ∀ (S : Digested) (a f₁ : Tab K), S.Fits → S.M.Solves S.pins.t S.pins.g₁ →
    On S.pins.g₀ S.ids₁ a → a ≠ 0 → Commits cm S.pins.g₀ S.ids₁ a f₁ →
    S.parts.Circuit a → S.parts.Ring a → S.parts.Tie a → S.parts.Pub a → Filled S.pins.n S.l.s (S.slotsOf a) →
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ)) (fun out => ∀ c ∈ out, c.Holds S.data) (S.parts.tree f₁)

end Aggregate.Iop.Inner.Any
