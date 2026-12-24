import Refine.Yedoma.Statement.Layout
import Refine.Yedoma.Statement.Dealt
/-! # A layout against the net of its plan

What a party or the coordinator may rely on once the program of a batch is built, and what its vectors hold on true replies. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Ring)
open Deal (Lines Dealing Dealt Opened Covers)
open _root_.ExactSeeds.Lines (Bit bit num agree fold NonceFits payNumber tableA tableB)
open profile (Kind)

namespace Net
variable (n : Net)
/-- u is a reply of c bits that stands after round r, or a list or vector of c lanes that the parties give after round r. -/
def Replied (c r : ℕ) (u : Public) : Prop := ∃ x ∈ n.shown u, x.ring = .Bit ∧ x.count = c ∧ c < lanes ∧ x.reply ∧ x.ready ≤ r
def Asked (ring : Ring) (c r : ℕ) (u : Public) : Prop := n.shown u = some ⟨ring, c, r, false, .free⟩ ∧ c < lanes
/-- w is an output of c bits. -/
def Out (c : ℕ) (w : Wire) : Prop := n.Bits w c ∧ ∃ x ∈ n.node w, x.output
/-- w holds c values of this ring, is of this kind and stands after round r. -/
def Is (ring : Ring) (c r : ℕ) (made : Made) (w : Wire) : Prop :=
  ∃ x ∈ n.node w, x.ring = ring ∧ x.count = c ∧ c < lanes ∧ x.ready = r ∧ x.made = made
end Net

/-- The digits with this many bits on c lanes. The lists are given after round tops, and the digits above the bits open in the next. -/
def Digits.Stand (x : Digits) (n : Net) (bits c tops : ℕ) : Prop :=
  x.bits = bits ∧ n.Asked .Residue c tops x.picks ∧ n.Asked .Bit c tops x.has ∧ x.rest.length = 6 - bits ∧
    ∀ u ∈ x.rest, n.Replied c (tops + 1) u ∧ n.Replied c n.last u
/-- A lot without what the later steps fill in. -/
def Lot.bare (x : Lot) : Lot := { x with places := none, digits := [], lambda := none }
/-- The run of gates in turn t on c lanes. Each leader knows its bits, and the holders outside the set know the last ones. -/
def GateRun.Stands (g : GateRun) (n : Net) (f t c : ℕ) : Prop :=
  g.senders = inTurn n.parties.preparers t (f + 1) ∧ g.set = setOf (g.senders.take f) ∧ g.bits.length = f + 1 ∧
  (∀ i ≤ f, g.bits[i]!.length = 10 ∧ ∀ w ∈ g.bits[i]!, n.Is .Bit c 0 .drawn w ∧ ∀ x ∈ n.node w, ∀ j < n.terms.n.val,
    x.known.val.testBit j ↔ if i < f then j = g.senders[i]! else ¬ g.set.val.testBit j) ∧
  n.Is .Residue c 0 .drawn g.mu ∧ n.sum g.sum.1 = some (c, 1) ∧ n.shown g.sum.2 = some ⟨.Residue, c, 1, true, .free⟩ ∧
  n.Is .Residue c 1 .given g.side ∧ 1 ≤ n.last
/-- The powers of c digits with this many bits. The first one is given after round r. -/
def PowersStand (n : Net) (bits c r : ℕ) (l : List Wire) : Prop :=
  if c = 0 then l = [] else l.length = 2 ^ bits - 1 ∧ r ≤ n.last ∧ (∀ w ∈ l.head?, n.Is .Short c r .given w) ∧
    ∀ w ∈ l.tail, ∃ k ≤ n.last, n.Is .Short c k .kept w

namespace Layout
variable (L : Layout) (n : Net)
/-- The round in which late numbers are entered. -/
def lateRound : ℕ := L.rounds[1]! + 1 + if 0 < L.profile.leaders then 0 else 1
/-- The rounding of count attempts from first on. Under leaders, each run of attempts with one turn has its entries. Else the
differences open, and the first word absorbs them. -/
def Rounds (turns : List ℕ) (first count : ℕ) (r : Rounding) : Prop :=
  let f := L.profile.leaders
  Covers L.dealing r.lines ∧ r.lines.long ∧ count * 1536 ≤ r.lines.count ∧
  (if 0 < f then r.opened = [] ∧ r.runs.map (fun x => (x.1, x.2.1)) = stretches ⟨.Low, first, count, none, [], 0, none⟩ turns ∧
      ∀ x ∈ r.runs, x.2.2.length = f + 1 ∧ ∀ w ≤ f, let e := L.dealing.entries[x.2.2[w]!]!
        let leaders := inTurn n.parties.preparers turns[x.1]! f
        x.2.2[w]! < L.dealing.entries.length ∧ e.count = x.2.1 * 1536 ∧ e.long ∧ e.late ∧ e.source = none ∧
          if w < f then ∃ b a, e.owner = .dealer leaders[w]! b a else e.owner = .outside (setOf leaders)
    else r.runs = [] ∧ Pieces.Cover n (count * 1536) L.rounds[1]! r.opened ∧ ∀ y ∈ r.lines.words[0]!,
      L.dealing.entries[y.1]!.late ∧ L.dealing.entries[y.1]!.source ≠ none ∧ y.2.2 = L.dealing.entries[y.1]!.count)
/-- A lot after all steps. counts gives the digits by slot and size. -/
def Fills (counts : ℕ → ℕ → ℕ) (x : Lot) : Prop :=
  (if x.kind = .Low then x.places = none else ∃ u ∈ x.places, n.Asked .Residue (x.count * x.size) L.rounds[0]! u) ∧
  (∃ w ∈ x.lambda, n.Out x.lanes w) ∧ x.digits.length = 2 ∧ ∀ i < 2, let y := x.digits[i]!
    y.Stand n (if i = 0 then (shape x.kind).inner else (shape x.kind).outer) x.lanes L.rounds[2]! ∧
    y.theta.length = y.bits ∧ (∀ u ∈ y.theta, n.Replied x.lanes n.last u) ∧ y.place.length = x.lanes ∧
    ∀ lane < x.lanes, y.place[lane]! < counts (x.shortSlot L.profile L.order lane) (y.bits - 4)
/-- Slot s after all steps. -/
structure Holds (turns : List ℕ) (counts : ℕ → ℕ → ℕ) (s : ℕ) (l : Slot) : Prop where
  lots : l.lots.map Lot.bare = (lotsIn L.profile L.order s).1 ∧ ∀ x ∈ l.lots, L.Fills n counts x
  lines : Covers L.dealing l.nonces ∧ Covers L.dealing l.digits ∧ Covers L.dealing l.masks ∧
    l.nonces.long ∧ ¬ l.digits.long ∧ ¬ l.masks.long ∧ l.pools = (noncePools L.profile L.order l.lots).2
  nonces : (0 < l.nonces.groups ↔ ∃ x ∈ l.lots, x.kind ≠ .Low) ∧
    (0 < l.nonces.groups → 0 < L.rounds[0]! ∧ l.top.length = 3) ∧ ∀ u ∈ l.top, n.Replied l.nonces.count L.rounds[0]! u
  digits : 0 < L.rounds[2]! ∧ l.digitTop.length = 4 ∧ ∀ u ∈ l.digitTop, n.Replied l.digits.count L.rounds[2]! u
  rounding : (l.rounding = none → ∀ x ∈ l.lots, x.kind ≠ .Low) ∧ ∀ r ∈ l.rounding, ∃ x ∈ l.lots.getLast?, x.kind = .Low ∧
    L.Rounds n turns x.first x.count r ∧ r.tops.length = 4 ∧
    ∀ y ∈ r.tops, List.Forall₂ (fun w run => n.Out run.2 w) y (topRuns L.profile x.count r.lines.count)
  tables : let c := (lotsIn L.profile L.order s).2
    l.maskOf.length = c ∧ (∀ k ∈ l.maskOf, k < l.masks.count) ∧ l.high.length = 34 ∧ l.low.length = 32 ∧ ∀ w ∈ l.high ++ l.low, n.Out c w
  /-- No line of masks serves two slots of the test. -/
  once : l.maskOf.Nodup
/-- **The layout against the net.** -/
structure Stands (U : U32) (carried : List New) : Prop where
  formed : L.Formed ∧ L.profile.Fits n.terms ∧ L.order.Fits L.profile carried ∧ card U = L.profile.m ∧ n.parties.preparers = U ∧
    n.parties.outsiders = 0#u32 ∧ n.run = false
  rounds : L.rounds.length = 4 ∧ L.rounds[1]! = (if NamesNew L.order then L.rounds[0]! else 0) ∧ L.rounds[3]! = L.rounds[2]! + 1 ∧
    L.rounds[0]! ≤ n.last ∧ L.rounds[2]! ≤ n.last ∧ n.last < late
  dealing : Dealt L.dealing n ∧ L.dealing.code = L.profile.codeOf ∧ Opened L.dealing n false 1 ∧ Opened L.dealing n true L.lateRound ∧
    ∀ i < L.dealing.entries.length, L.dealing.entries[i]!.late → ∃ l ∈ L.slots, ∃ r ∈ l.2.rounding,
      if 0 < L.profile.leaders then ∃ x ∈ r.runs, i ∈ x.2.2 else ∃ y ∈ r.lines.words[0]!, y.1 = i
  lists : ∀ x ∈ L.lists, n.Asked .Residue x.2.length 0 x.1 ∧ Play.Fit32 x.2
  gates : let (c, m) := (L.order.gates * 1536, L.profile.m)
    L.gates.length = (if c = 0 then 0 else m) ∧ ∀ t (h : t < L.gates.length), L.gates[t].Stands n L.profile.f t (Pieces.size c m t)
  slots : L.slots.map (·.1) = (List.range L.profile.slots).filter (fun s => (lotsIn L.profile L.order s).1 ≠ []) ∧
    ∃ counts : ℕ → ℕ → ℕ, (∀ l ∈ L.slots, L.Holds n (turns L.order carried) counts l.1 l.2) ∧ L.powers.length = L.profile.slots ∧
      ∀ r < L.profile.slots, L.powers[r]!.length = 3 ∧ ∀ b < 3, PowersStand n (b + 4) (counts r b) L.rounds[3]! (L.powers[r]!)[b]!
  guards : n.guards = L.profile.guarding (guardsOf L.order.online U)
end Layout

/-- **Under the laws, new returns** on each formed order, with a layout that stands against the net of its plan. -/
def LayoutReturns : Prop := ∀ [Engine] E, Laws E → ∀ p t U (o : Order) carried, o.Formed → (∀ x ∈ carried, x.turn < lanes) →
  ∃ r ∈ Layout.new p t U o carried, ∀ a ∈ r.toOption, ∃ n R, E.Plans a.2 n R ∧ a.1.profile = p ∧ a.1.order = o ∧ n.terms = t ∧
    a.1.Stands n U carried
/-- A lane of some lines, or none. -/
def Within (l : Lines) (x : List ℕ) : Prop := ∀ k ∈ x, k = noLane ∨ k < l.count
/-- **The replies are read** once they stand. -/
def RepliesReturn : Prop := ∀ (L : Layout) n U carried (y : Replies) done, L.Stands n U carried → y.Stand n done →
  (∀ l ∈ L.slots, (L.rounds[0]! ≤ done → ∃ x ∈ l.2.places y, List.Forall₂ (fun (z : Lot) row =>
      row.length = (if z.kind = .Low then 0 else z.count * z.size) ∧ Within l.2.nonces row) l.2.lots x) ∧
    (L.rounds[2]! ≤ done → ∃ x ∈ l.2.picked L.profile L.order y, List.Forall₂ (fun (z : Lot) rows =>
      rows.length = 2 ∧ ∀ row ∈ rows, row.length = z.lanes ∧ Within l.2.digits row) l.2.lots x)) ∧
  (n.last ≤ done → ∃ x ∈ L.whole y, x.1.length = L.order.kept.length ∧ x.2.1.length = L.order.fresh.length ∧
    x.2.2.length = L.order.attempts.length)

/-! ## True replies -/
namespace Values
variable (V : Values)
/-- The line in lane k: the row of the code on the numbers that dealers entered, plus the offset. -/
def line (D : Dealing) (l : Lines) (k : ℕ) : ℕ :=
  let width := Deal.width l.long
  (D.code.row l.count (fun w i => (num width fun d => joined V.bit (l.words[w]!.filterMap (D.part d)) i : ℤ)) k + D.code.offset width).toNat
/-- The bits of some vectors, or of public vectors, in lane k. -/
def row (x : List Wire) (k i : ℕ) : Bit := x[i]?.elim 0 (V.bit · k)
def shownRow (x : List Public) (k i : ℕ) : Bit := x[i]?.elim 0 (V.shownBit · k)
/-- The bits f of the line that the list u picks for lane k among c lines, or zeros. -/
def picked (u : Public) (c : ℕ) (f : ℕ → ℕ → Bit) (k : ℕ) : ℕ → Bit := if V.list u k < c then f (V.list u k) else 0
end Values
/-- The flag and the payload of place i of part a. y gives the low digits of the lines of nonces. -/
def Slot.near (l : Slot) (L : Layout) (V : Values) (y : ℕ → ℕ → Bit) (x : Lot) (a i : ℕ) : Bit × (ℕ → Bit) :=
  match x.places, l.rounding with
  | some u, _ =>
    let z := V.picked u l.nonces.count y ((shape x.kind).lane x.count i a)
    (agree z 9 19, fun b => if b < 9 then z b else if b = 10 then z 19 else 0)
  | none, some r =>
    let z := mid L.dealing.code (V.line L.dealing r.lines (rounded L.profile x.count a i))
    (z.flag, fun b => if b < 11 then z.pay z.z b else 0)
  | none, none => 0
/-- **What a slot shows and gives** is what the model's circuits make of the entered numbers and the lists of lanes: the tops of
nonces and digits, the digits of w₁, and for each slot of the test λ and, if no cap is passed, θ and the tables A and B. -/
def Slot.True (l : Slot) (L : Layout) (V : Values) : Prop :=
  let digit (k : ℕ) := bit (fold 10 3 (V.line L.dealing l.digits k))
  ∃ y : ℕ → ℕ → Bit,
    (∀ k < l.nonces.count, NonceFits L.dealing.code.gap (V.line L.dealing l.nonces k) (num 3 (V.shownRow l.top k)) (y k)) ∧
    (∀ k < l.digits.count, ∀ i < 4, V.shownRow l.digitTop k i = digit k (6 + i)) ∧
    (∀ r ∈ l.rounding, ∀ x ∈ l.lots.getLast?, ∀ i < 4, ∀ s < L.profile.slots, ∀ k < x.count * (L.profile.top s).2,
      let z := mid L.dealing.code (V.line L.dealing r.lines (x.count * (L.profile.top s).1 + k))
      V.row r.tops[i]! k s = z.w1 z.z i) ∧
    ∀ x ∈ l.lots, ∀ a < x.count, ∀ j < (shape x.kind).slots,
      let (lane, T) := (j * x.count + a, layoutOf x.kind)
      ∃ (φ place got : ℕ → Bit) (pay : ℕ → ℕ → Bit), (∀ i < x.size, (φ i, pay i) = l.near L V y x a i) ∧
        (T.ok φ = 1 → place = T.place φ j ∧ got = T.got φ pay j) ∧
        (∀ w ∈ x.lambda, V.bit w lane = T.mark φ pay j) ∧
        (∀ i < 2, let z := x.digits[i]!
          let v := V.picked z.picks l.digits.count digit lane
          (∀ b < z.bits, V.shownRow z.theta lane b = place (i * (shape x.kind).inner + b) * V.shownBit z.has lane + v b) ∧
            ∀ b < 6 - z.bits, V.shownRow z.rest lane b = v (z.bits + b)) ∧
        let sum := V.line L.dealing l.masks l.maskOf[x.start + lane]! + payNumber got + if x.kind = .Low then (1 + got 9).val else 0
        (∀ h < 34, V.row l.high (x.start + lane) h = tableA (T.live φ pay j) (bit (fold 10 3 sum)) h) ∧
          ∀ k < 32, V.row l.low (x.start + lane) k = tableB (bit (fold 10 3 sum)) k
/-- The pools lie apart among the groups of the lines, and no entry under the lines reads a reply. -/
def Deal.Lines.Apart (l : Lines) : Prop := ∀ i < l.pools.length, ∀ j < i, l.pools[j]!.1 + l.pools[j]!.2 ≤ l.pools[i]!.1
def Deal.Early (D : Dealing) (l : Lines) : Prop := ∀ w ∈ l.words, ∀ x ∈ w, D.entries[x.1]!.late = false
/-- The numbers of dealers and of the leaders of gates are bound to their sides. -/
structure Layout.Links (L : Layout) (n : Net) : Prop where
  dealing : Deal.Bound L.dealing n false ∧ Deal.Bound L.dealing n true
  gates : ∀ g ∈ L.gates, ∃ t, n.tie t = some ([g.side], g.senders.zip (g.bits.take L.profile.f))
  lines : ∀ l ∈ L.slots, l.2.nonces.Apart ∧ l.2.digits.Apart ∧
    Deal.Early L.dealing l.2.nonces ∧ Deal.Early L.dealing l.2.digits ∧ Deal.Early L.dealing l.2.masks
/-- Vector i of some powers holds the power i + 1 of the first one. -/
def Values.Raised (V : Values) (n : Net) (l : List Wire) : Prop :=
  ∀ i (h : i < l.length), ∀ k < n.count l[i], V.short l[i] k = V.short l[0] k ^ (i + 1)
/-- **On true replies each slot is true**, for values that agree with the net against which the layout stands and hold its fixed lists. -/
def LayoutTrue : Prop := ∀ [Engine] E (V : Values), Laws E → ∀ p t U (o : Order) carried, o.Formed → (∀ x ∈ carried, x.turn < lanes) →
  ∃ r ∈ Layout.new p t U o carried, ∀ a ∈ r.toOption, ∃ n R, E.Plans a.2 n R ∧ a.1.Stands n U carried ∧ a.1.Links n ∧
    (V.Agree n → (∀ x ∈ a.1.lists, ∀ i < x.2.length, V.list x.1 i = x.2[i]!) →
      (∀ l ∈ a.1.slots, l.2.True a.1 V) ∧ ∀ x ∈ a.1.powers, ∀ l ∈ x, V.Raised n l)

end Refine.Yedoma
