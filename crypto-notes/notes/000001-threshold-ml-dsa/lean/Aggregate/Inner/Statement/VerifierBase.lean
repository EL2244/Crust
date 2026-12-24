import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Inner.Statement.Link
import Aggregate.Inner.Statement.Parameters
import Aggregate.Inner.Statement.RingCheckBase
import Aggregate.Inner.Statement.Step
import Aggregate.Outer.Statement.FieldInstances
/-! # The inner proof, whole, at the three size classes

This module assembles the verifier of the inner proof from its parts: the front rounds, the arithmetic table with the
link, link 1, the Boolean half and the opening. Its structure `Statement` holds one size class and one statement. Its
`parts` fixes the field constants, the sent columns of the three oracles and the fixed tables whose claims leave the
verifier. The fields are those of section 1 of specs/aggregate-proof-system.md, and the size classes are those of
section 1 of specs/aggregate-inner-proof.md, in the form with the ring digest and 16 spare slots (section 1 of specs/two-layer-variants.md). It also defines
`list`, the list of candidate witnesses for the slot oracle O1, and
states soundness
(`BaseStmt`). -/
open Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (eachCirc)
open scoped Classical

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Fields (K E4)

noncomputable instance fintypeK : Fintype K := Fintype.ofFinite K
noncomputable instance fintypeE4 : Fintype E4 :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [card_E4]; positivity))

/-- A value holds one size class and one statement of the inner proof: `pins` holds the class's parameters, and `M` holds
the shape and wirings of the arithmetic table with the bitmap and the absorbed count `s`. `ids₁` holds the sent
columns of the slot oracle O1, and `l` holds the key table's rows, the set offsets with their messages, and the digest
words. `msg j k` is word k of row j of the message table. -/
structure Statement where
  pins : Pins
  M : Rm K
  ids₁ : Finset ℕ
  l : Decode.InnerStmt
  msg : ℕ → ℕ → BitVec 64

namespace Statement
variable (S : Statement)

/-- The parameters of the front rounds of the inner verifier, taken from `pins`. They are the class number `n`, the query
count `t`, the cap and the grinding widths of the ring check in section 5 of specs/aggregate-inner-proof.md. -/
def front : FrontPins :=
  ⟨S.pins.n, S.pins.t, S.pins.capLog, S.pins.gW, S.pins.gR, S.pins.gSlot, S.pins.gPhi, S.pins.gReg,
    S.pins.gRound⟩

/-- The data of the Boolean half, section 8 of specs/aggregate-inner-proof.md. It holds the element `xK`, the word
0x033ce8beddc8a656, the constants t1, t2, t3 = cb_8, cb_16, cb_32 and the element `Fields.Y` of E_4. It also holds the
absorbed count `s`, the slot circuit `eachCirc` and the message table `msg`. -/
noncomputable def bool8 : Bool8 K E4 :=
  ⟨xK, word 0x033ce8beddc8a656, cb 8, cb 16, cb 32, Y, S.M.s, eachCirc,
    S.msg⟩

/-- The five fixed tables whose claims leave the inner verifier, as in section 10 of specs/aggregate-inner-proof.md, with
their row bits `rb` and column bits `cb`. They are the slot circuit's table, then `gamma`, `beta` and `alpha`, each 1
where its wiring sends a place to an entry, then `omega` from section 7. -/
noncomputable def data : Data E4 where
  rb := ![20, S.M.lmc + 5, S.M.lc + 4, S.M.lc + 4, 11]
  cb := ![20, S.M.lc, S.M.lv1, S.M.l3 + 1, 9]
  tab := ![slotTable E4 eachCirc,
    fun x y => if S.M.gamma (32 * (S.M.mc + x % 2 ^ S.M.lmc) + x / 2 ^ S.M.lmc) = some y then 1 else 0,
    fun x y => if S.M.beta (16 * (x % 2 ^ S.M.lc) + x / 2 ^ S.M.lc) = some y then 1 else 0,
    fun x y => if S.M.alpha (16 * (x % 2 ^ S.M.lc) + x / 2 ^ S.M.lc) = some y then 1 else 0,
    fun x y => if omegaAt x = some y then 1 else 0]

/-- Reads a table `a` of the slot oracle `O1` as slots. `slotsOf a i k` is word `k` of slot `i`, laid out as in section 4
of specs/aggregate-inner-proof.md. -/
noncomputable def slotsOf (a : Tab K) : ℕ → ℕ → BitVec 64 := slots Fields.β S.pins.n S.pins.lr0 a

/-- The absorbed count `S.M.s` is the true count of used slots for the statement `S.l`. It equals 16 plus the bitmap's
weight, as in section 1 of specs/two-layer-variants.md. It lies between 16 and the slot count 2^n, for n =
`S.pins.n`. -/
def Counted : Prop := Count S.l S.pins.n S.M.s

/-- This assembles the inner verifier at one class and statement from the constants `β` and `cm`, the sizes, the sent
columns, the fixed tables, and six parts: two front parts, the arithmetic table with the link, link 1, the Boolean
half and the opening. `Good a` says that the slots of `a` are good for `S.l` whenever `On S.pins.g₀ S.ids₁ a` holds,
`Ring a` joins the ring equations with the digest equations, and `Tie a` ties the slots to the digest words. `Count`,
`Circuit`, `Middle`, `Checks` and `Rows` are the conditions on the count, the slot circuit, the front's intermediate
state, the checks of the ring check and the rows of the arithmetic table. -/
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
  boolean := S.bool8.boolean S.pins.n S.pins.lr0
  opening := Open.opening Fields.β cm (S.pins.toOpen S.ids₁ (S.M.ids₂ ∪ S.M.ids₃))
  Count := S.Counted
  Good a := On S.pins.g₀ S.ids₁ a → S.l.Good (S.slotsOf a)
  Ring a := S.l.Ring (S.slotsOf a) ∧ S.l.DigestRows (S.slotsOf a)
  Tie a := S.l.Clear (S.slotsOf a)
  Circuit := S.bool8.Circuit Fields.β S.pins.n S.pins.lr0
  Middle := Middle Fields.β S.l S.pins.n S.pins.lr0 S.M.s
  Checks := Checks Fields.β S.l S.pins.n S.pins.lr0 S.M.hc S.pins.t S.M.s
  Rows := S.M.Rows

/-- The size class is one of the three, and the shape `S.M` passes its tests and has that class's numbers: field basis,
`nu`, row bits, levels, `KB`, grinding, `lr`, and the clear block's length. `S.M.lck = 2` gives `CK` its four rows,
and the clear items have the count and lengths of section 5. The shape's bitmap is the statement's bitmap, and the
column numbers `S.ids₁` of `O1` lie below 2^kappa of group 0. -/
def Fits : Prop :=
  S.pins ∈ [pins8, pins10, pins12] ∧ S.M.Ok ∧ S.M.β = Fields.β ∧ S.M.n = S.pins.n ∧
    S.M.lr0 = S.pins.lr0 ∧ S.M.hc + 1 = S.pins.g₁.logMsg ∧ S.M.kappa = S.pins.g₁.kappa ∧
    S.M.KB = S.pins.kb ∧ S.M.grind = S.pins.gR0 ∧ S.M.lr = S.pins.lr ∧
    S.M.lclear = S.pins.lclear ∧ S.M.lck = 2 ∧ S.M.nItems = nItems S.pins.n S.pins.t ∧
    S.M.len = itemLen S.pins.n S.pins.t ∧ S.M.bm = S.l.bm ∧ S.ids₁ ⊆ range (2 ^ S.pins.g₀.kappa)

/-- For each set offset `i` of the bitmap and each `k < 27`, word `k` of the message table's row at the slot of `i` equals
word `k` of `words(M')`, where `M'` is the message at that offset. This is the message table of section 7 of specs/moraine-two-layer.md, and with one message it
gives every used slot that message's words. -/
def Messages : Prop := ∀ i ∈ S.l.bm, ∀ k < 27, S.msg (S.l.slot i) k = Slot.sw (S.l.M i) k

/-- This is the list of candidate witnesses for the slot oracle O1 at the committed word `f₁`, given as a set of tables.
It is `listAt` at the map `Fields.cm` of the code, the parameters `S.pins.g₀` of group 0 of the opening and the sent
columns `S.ids₁`. -/
def list (f₁ : Tab K) : Set (Tab K) := listAt cm S.pins.g₀ S.ids₁ f₁

end Statement

/-- Soundness of the inner proof, with the extractor decoding the slot oracle `O1`. Take any class and statement `S` that
satisfies `Fits`, and any committed word `f₁`. Assume that, when the bits of `s` match the bitmap, the shape states
section 5's checks and `Messages` holds. If no table in the list of `O1` at `f₁` is good, then each round leaves the
doomed set with chance at most 2^-218. Every doomed end refuses or leaves a claim that is false on the tables
`S.data`. -/
def BaseStmt : Prop :=
  ∀ (S : Statement) (f₁ : Tab K), S.Fits → (S.Counted → S.M.Means S.l S.pins.t ∧ S.Messages) →
    (∀ a ∈ S.list f₁, ¬ S.l.Good (S.slotsOf a)) →
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ c ∈ out, c.Holds S.data)
      (S.parts.tree f₁)

end Aggregate.Iop.Inner
