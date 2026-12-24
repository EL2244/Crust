import Refine.SeedEngine.Statement.Sizes
/-! # How a program is built

Section 2 of specs/seed-engine.md, with the guards and seals of section 12: each call of the builder as a function on the program so far, for bits, residues modulo q, P and the large prime, K, F and values modulo 2^n.
The rules on the large prime stand in section 1 of specs/frazil.md.
A call that breaks a rule marks the program as refused. finish adds the link (Algorithm 3) and the check (Algorithm 4). -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- A number as a word, a set or a rule, and a list as a vector. -/
def word (n : ℕ) : Usize := ⟨.ofNat _ n⟩
def set (n : ℕ) : U32 := ⟨.ofNat _ n⟩
def ruled (i : ℕ) : U64 := ⟨.ofNat _ (2 ^ i)⟩
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
def snoc {α : Type} (v : alloc.vec.Vec α) (x : α) : alloc.vec.Vec α := vec (v.val ++ [x])
/-- A step of the builder. -/
abbrev Makes := StateM Program
def card (U : U32) : ℕ := (members U.val).card
def Within (U V : U32) : Prop := U.val &&& V.val = U.val
def most (l : List ℕ) : ℕ := l.foldr max 0

/-! ## Parts of calls -/
/-- The program is refused unless p holds. -/
def need (c : Program) (p : Prop) : Program := { c with refused := c.refused || !decide p }
def wire (c : Program) (w : Wire) : Node := node c.plan w.val
/-- The ten rings of these calls, which leave out those modulo p. -/
def RingOk (r : Ring) : Prop := PlainRing r ∨ WideRing r
/-- The rings of values modulo 2^n, and those that serve checks alone. -/
def Binary (r : Ring) : Prop := ∃ n, r = .Z n
def Inner (r : Ring) : Prop := (∃ n, r = .L n) ∨ r = .Six ∨ r = .Large6
/-- Wires modulo a prime and over its check ring lie in slot 0, and the others in the present slot. -/
def slotOf (c : Program) (ring : Ring) : Usize :=
  if ring = .Residue ∨ ring = .F ∨ ring = .P ∨ ring = .Six ∨ ring = .Large ∨ ring = .Large6 then 0#usize else c.slot
def Here (c : Program) (w : Wire) : Prop := (wire c w).slot = slotOf c (wire c w).ring ∨ (wire c w).slot = c.slot
def IsBits (c : Program) (w : Wire) (count : Usize) : Prop := (wire c w).ring = .Bit ∧ (wire c w).count = count ∧ Here c w
def holders (c : Program) : U32 := set (2 ^ c.plan.terms.n.val - 1)
def one (j : Usize) : U32 := set (2 ^ (j.val % 32))
def addNode (n : Node) : Makes Wire := fun c =>
  (word c.plan.nodes.val.length, need { c with plan.nodes := snoc c.plan.nodes n } (0 < n.count.val))
def newNode (ring : Ring) (count ready : Usize) (known : U32) (op : Op) : Makes Wire := fun c =>
  addNode ⟨ring, count, ready, known, false, slotOf c ring, false, op⟩ c
def addShown (ring : Ring) (count ready : Usize) (given : Bool) : Makes Public := fun c =>
  (word c.plan.publics.val.length, { c with plan.publics := snoc c.plan.publics ⟨ring, count, ready, given⟩ })
/-- A place with no form, mask or reply yet. -/
def bare (round : Usize) (kind : Kind) (ring : Ring) (count : Usize) (senders : U32) : Step :=
  ⟨round, kind, ring, count, senders, none, none, none, none, none, none, false, 0#usize, none, none, vec [], vec [], 0#u32, 0#usize⟩
/-- While the word of the program is on, a new place is noted as sealed. -/
def enrolled (P : Plan) : Option sealed.Seals :=
  P.seals.map fun S => if S.on then { S with forced := snoc S.forced (word P.steps.val.length) } else S
def addStep (s : Step) : Makes Place := fun c =>
  (word c.plan.steps.val.length, need { c with plan.steps := snoc c.plan.steps s, plan.seals := enrolled c.plan }
    (0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers))
def addLine (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) (c : Program) :
    Program := { c with plan.lines := snoc c.plan.lines ⟨ring, count, f, w, u, slot, ruled rule, none, vec [], 0#usize⟩ }
/-- The unit of the pieces of a ring, and how many of them count values read. -/
def unitOf : Ring → program.Unit
  | .Z n | .L n => .Number (word (if n.val ≤ 16 then 2 else if n.val ≤ 32 then 4 else 8))
  | .P | .Six => .Prime
  | .Large | .Large6 => .Large
  | ring => if ring = .Bit ∨ ring = .K then .Word else .String
def room : Ring → ℕ → ℕ
  | .Bit, c => (c + 63) / 64
  | .K, c => 4 * c
  | .F, c => 11 * c
  | .L _, c => 256 * c
  | .Six, c | .Large6, c => 6 * c
  | _, c => c
/-- The parties that know the values of a family, and the rule on its sets. -/
def knows (c : Program) : Family → U32
  | .All => 0#u32
  | .Known j _ => one j
  | .One U => holders c &&& ~~~U
def Admits (c : Program) : Family → Prop
  | .All => True
  | .Known j V => j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧ Within V (holders c) ∧ card V ≤ c.plan.terms.f.val ∧
      ¬ V.val.testBit j.val
  | .One U => Within U (holders c) ∧ card U = c.plan.terms.f.val
/-- A wire from the long streams. It follows the wires of the last region that is not apart and has its stream, family, unit and slot, or opens a region.
Values modulo 2^n and the large prime take all sets. -/
def drawnAs (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : Makes Wire := fun c =>
  let G : Region := ⟨u, family, unit, slot, 0#u32, (0#usize, 0#usize), none, false, 0#usize, 0#usize⟩
  let all := c.plan.regions.val
  let r := (((List.range all.length).filter fun i => { all[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD all.length
  let old := all.getD r G
  addNode ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed, .Drawn (word r) old.len⟩ (need { c with
    plan.regions := vec ((all ++ if r < all.length then [] else [G]).set r { old with len := word (old.len.val + room ring count.val) }) }
    (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large)))
def drawn (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed := false) : Makes Wire := fun c =>
  drawnAs u family ring count (unitOf ring) (slotOf c ring) sealed c
/-- The second forms of the pieces of the drawn wire w. -/
def second (w : Wire) (ring : Ring) (sealed : Bool) : Makes Wire := fun c => match (wire c w).op with
  | .Drawn r a => addNode ⟨ring, (wire c w).count, 0#usize, 0#u32, false, slotOf c ring, sealed, .Second r a⟩ c
  | _ => (w, c)
/-- A wire over all sets in a region of its own, which may copy the pieces of an earlier one. -/
def apartAs (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : Makes Wire := fun c =>
  addNode ⟨ring, count, 0#usize, 0#u32, false, slot, sealed, .Drawn (word c.plan.regions.val.length) 0#usize⟩ { c with
    plan.regions := snoc c.plan.regions ⟨u, .All, unit, slot, 0#u32, (0#usize, 0#usize), copy, true, word (room ring count.val), 0#usize⟩ }
def apart (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : Makes Wire := apartAs u ring count slot copy (unitOf ring) false
/-- An input or kept place: a mask, the reply, and the wire that is their sum. -/
def masked (s : Step) (family : Family) (known : U32) : Makes Wire := do
  let a ← drawn .Mask family s.ring s.count
  let u ← addShown s.ring s.count s.round false
  let o ← newNode s.ring s.count s.round known .Shown
  let _ ← addStep { s with mask := some a, «public» := some u, out := some o }
  pure o
/-- A place whose reply all read. -/
def told (s : Step) : Makes (Place × Public) := do
  let u ← addShown s.ring s.count s.round false
  let p ← addStep { s with «public» := some u }
  pure (p, u)
/-- The first wire of a form gives its ring, count and slot. -/
def head (c : Program) (f : Form) : Node := node c.plan (formWires f)[0]!
def readyOf (c : Program) (f : Form) : ℕ := most ((reads f).map fun w => (node c.plan w).ready.val)
def Shaped (c : Program) (f : Form) : Prop := ∀ w ∈ formWires f, let n := node c.plan w
  n.ring = (head c f).ring ∧ n.count = (head c f).count ∧ Here c (word w) ∧ n.slot = (head c f).slot ∧ n.sealed = false
/-- No form lies in a ring that serves checks alone, and a star has the sizes of StarOk. -/
def Starred (c : Program) (f : Form) : Prop := ¬ Inner (head c f).ring ∧ ∀ a ∈ f.star,
  StarOk c.plan (head c f).ring (head c f).count.val a.1.val a.2.val ∧ ∀ w ∈ [a.1, a.2], Here c w ∧ (wire c w).sealed = false
def Panel (c : Program) (U : U32) (products : Prop) : Prop := (if products then 2 else 1) * c.plan.terms.f.val < card U
/-- The place that sends a form. It is packed if there are slots, packing is on, all preparers send, and it holds bits or values modulo 2^n or
opens residues modulo q. -/
def sends (c : Program) (kind : Kind) (f : Form) (U : U32) (after : Usize) : Step :=
  let n := head c f
  { bare (word (max (readyOf c f) after.val + 1)) kind n.ring n.count U with
    form := some f, slot := n.slot
    packed := if 1 < c.plan.terms.slots.val ∧ c.packs ∧ (n.ring = .Bit ∨ n.ring = .Residue ∧ kind = .Open ∨ Binary n.ring) ∧
      U = c.plan.parties.preparers then some n.slot else none }
def Sendable (c : Program) (kind : Kind) (f : Form) (U : U32) (after : Usize) : Prop :=
  Shaped c f ∧ Panel c U (f.products.val ≠ [] ∨ f.star.isSome) ∧ ((sends c kind f U after).packed.isSome ∨ (head c f).slot.val = 0) ∧
    Starred c f
def opened (f : Form) (U : U32) (after : Usize) (rule : ℕ) : Makes (Place × Public) := fun c =>
  let s := sends c .Open f U after
  let a := told s (need c (Sendable c .Open f U after))
  (a.1, addLine s.ring s.count f none (some a.1.2) (some s.slot) rule a.2)
def listed' (j : Usize) (ring : Ring) (count round : Usize) : Makes Wire :=
  masked (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j)

/-! ## The calls -/
def new (t : keys.Terms) (p : Parties) : Program :=
  ⟨⟨t, p, vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], 0#usize, 0#usize, none, 0#usize, vec [], false, vec [], false, vec [], none, none⟩,
    0#usize, false, true, (0#usize, 0#usize), ⟨false, vec [], 0#usize, 0#usize, 0#usize, vec [], (0#usize, 0#usize, 0#usize), 0#usize, 0#u64⟩, none, false,
    !decide (p.preparers.val ||| p.outsiders.val < 2 ^ t.n.val ∧ p.preparers.val &&& p.outsiders.val = 0 ∧ Within p.wide p.preparers ∧
      Within p.narrow p.preparers ∧ 2 * t.f.val < card p.wide ∧ t.f.val < card p.narrow ∧ (p.folds ∨ 3 * t.f.val < card p.preparers) ∧
      (t.slots.val = 1 ∨ card p.preparers = t.n.val))⟩
def turnTo (s : Usize) (c : Program) : Program := { c with slot := s }
/-- The call pack turns the packing of later places on or off. -/
def packing (on : Bool) (c : Program) : Program := { c with packs := on }
def output (w : Wire) (c : Program) : Program :=
  { c with plan.nodes := vec (c.plan.nodes.val.set w.val { wire c w with output := true }) }
def checkRing (bits : Usize) (c : Program) : Program := { need c (1 ≤ bits.val ∧ bits.val ≤ 41) with wide := some bits }
/-- The guards are named once, before the first place: f + 1 or more preparers of a batch, and all online parties of a run. -/
def guard (U : U32) (lean : Bool) (c : Program) : Program :=
  let all := c.plan.parties.preparers
  { need c (c.plan.steps.val = [] ∧ c.plan.seals = none ∧ Within U all ∧ c.plan.terms.f.val < card U ∧ (c.plan.run ∨ lean → U = all) ∧
      (lean → 1 < c.plan.terms.slots.val ∧ c.plan.run = false) ∧ c.plan.firm = none) with plan.seals := some ⟨U, lean, vec [], false⟩ }
def «seal» (on : Bool) (c : Program) : Program := { need c c.plan.seals.isSome with plan.seals := c.plan.seals.map ({ · with on }) }
def source (family : Family) (ring : Ring) (count : Usize) : Makes Wire := fun c => drawn .Source family ring count false (need c (¬ Inner ring))
def sourceUp (count : Usize) : Makes (Wire × Wire) := fun c =>
  let a := drawnAs .Source .All (zRing 17) count .Up c.slot false c
  let b := second a.1 .P true a.2
  ((a.1, b.1), b.2)
def sourceDown (count : Usize) : Makes (Wire × Wire) := fun c =>
  let a := drawnAs .Source .All .P count .Down c.slot true c
  let b := second a.1 (zRing 41) false a.2
  ((a.1, b.1), b.2)
def sourceSmall (count : Usize) : Makes (Wire × Wire × alloc.vec.Vec Wire) := fun c =>
  let a := (List.range c.plan.terms.slots.val).mapM (m := Makes)
    (fun s => apartAs .Source (zRing 17) count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) .Small true) c
  let b := second a.1[0]! .P false a.2
  let d := second a.1[0]! .Residue false b.2
  ((b.1, d.1, vec a.1), d.2)
def low (a : Wire) : Makes Wire := fun c =>
  newNode .Bit (wire c a).count (wire c a).ready 0#u32 (.Low a) (need c (Binary (wire c a).ring ∧ (wire c a).sealed = false ∧ Here c a))
def paired (count : Usize) : Makes (Wire × Wire) := fun c =>
  let a := apart .Source .Residue count 0#usize none c
  if c.slot.val = 0 then ((a.1, a.1), a.2) else
  let b := apart .Source .Residue count c.slot (some (word c.plan.regions.val.length)) a.2
  ((a.1, b.1), b.2)
/-- A source over K that is held in each slot, from the same pieces. -/
def sourceInAll (count : Usize) : Makes (alloc.vec.Vec Wire) := fun c =>
  let a := (List.range c.plan.terms.slots.val).mapM (m := Makes)
    (fun s => apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none)) c
  (vec a.1, a.2)
def given (ring : Ring) (count ready : Usize) (known : U32) : Makes Wire := fun c =>
  newNode ring count ready known .Given (need c ((known.val = 0 ∨ ring = .Bit) ∧ ¬ Inner ring))
def ofSet (U : U32) (count ready : Usize) : Makes Wire := fun c =>
  newNode .Bit count ready (knows c (.One U)) (.OfSet U) (need c (Admits c (.One U)))
def givenPublic (count ready : Usize) : Makes Public := addShown .Bit count ready true
def xor (a b : Wire) : Makes Wire := fun c =>
  let n := wire c a
  newNode .Bit n.count (word (max n.ready.val (wire c b).ready.val)) (n.known &&& (wire c b).known) (.Xor a b)
    (need c (IsBits c a n.count ∧ IsBits c b n.count))
def not (a : Wire) : Makes Wire := fun c =>
  newNode .Bit (wire c a).count (wire c a).ready (wire c a).known (.Not a) (need c (IsBits c a (wire c a).count))
def withPublic (a : Wire) (p : Public) (op : Op) : Makes Wire := fun c =>
  let u := shown c.plan p.val
  newNode .Bit u.count (word (max (wire c a).ready.val u.ready.val)) (wire c a).known op (need c (IsBits c a u.count ∧ u.ring = .Bit))
def and (a : Wire) (p : Public) : Makes Wire := withPublic a p (.And a p)
def flip (a : Wire) (p : Public) : Makes Wire := withPublic a p (.Flip a p)
def concat (l : List (Wire × Usize × Usize)) : Makes Wire := fun c =>
  newNode .Bit (word (l.map (·.2.2.val)).sum) (word (most (l.map fun x => (wire c x.1).ready.val)))
    (l.foldl (fun k x => k &&& (wire c x.1).known) (set (2 ^ 32 - 1))) (.Concat (vec l))
    (need c (∀ x ∈ l, IsBits c x.1 (wire c x.1).count ∧ x.2.1.val + x.2.2.val ≤ (wire c x.1).count.val))
def sumOf (l : List Wire) (b : Bool) : Makes Wire := fun c =>
  let count := (wire c l[0]!).count
  newNode .Bit count (word (most (l.map fun x => (wire c x).ready.val))) (l.foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1)))
    (.Sum (vec l) b) (need c (∀ x ∈ l, IsBits c x count))
def zeros (count : Usize) : Makes Wire := newNode .Bit count 0#usize (set (2 ^ 32 - 1)) .Zero
def note (j count round : Usize) : Makes (Place × Public) := fun c => told (bare round (.Note j) .Residue count (one j)) (need c (j.val < 32))
def input (j : Usize) (ring : Ring) (count round : Usize) : Makes Wire := fun c =>
  listed' j ring count round (need c (ring = .Bit ∨ ring = .Residue))
def keep (f : Form) (U : U32) (after : Usize) : Makes Wire := fun c =>
  let s := sends c .Kept f U after
  let a := masked s .All 0#u32 (need c (Sendable c .Kept f U after ∧ slotOf c s.ring = s.slot))
  (a.1, addLine s.ring s.count f (some a.1) none (some s.slot) 0 a.2)
/-- A kept place on bits whose mask is the low bit of the source w. -/
def keepUnder (f : Form) (U : U32) (after : Usize) (w : Wire) : Makes (Wire × Public) := fun c =>
  let s := sends c .Kept f U after
  let a := low w (need c (Sendable c .Kept f U after ∧ s.ring = .Bit ∧ (wire c w).count = s.count ∧ c.slot = s.slot ∧
    ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b))
  let u := addShown s.ring s.count s.round false a.2
  let o := newNode s.ring s.count s.round 0#u32 .Shown u.2
  let p := addStep { s with mask := some a.1, «public» := some u.1, out := some o.1, read := true } o.2
  ((o.1, u.1), addLine s.ring s.count f (some o.1) none (some s.slot) 0 p.2)
def «open» (f : Form) (U : U32) (after : Usize) : Makes Public := fun c => ((opened f U after 1 c).1.2, (opened f U after 1 c).2)
def loose (ring : Ring) (count v : Usize) (U : U32) (round : Usize) : Makes (Place × Wire) := fun c =>
  let a := drawn .Mask .All ring count true (need c ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0))
  let p := addStep { bare round (.Loose v) ring count U with mask := some a.1 } a.2
  ((p.1, a.1), p.2)
def sum (U : U32) (count round : Usize) : Makes (Place × Public) := told (bare round .Sum .Residue count U)
def cut (U : U32) (count : Usize) (k : Cut) (round : Usize) : Makes (Place × Public × Public) := fun c =>
  let u := addShown .Residue count round false (need c (0 < k.group.val ∧ k.group.val ∣ count.val ∧ 0 < k.kept.val ∧
    k.kept.val ≤ k.bits.val ∧ k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13))
  let v := addShown .Bit (word (count.val / max k.group.val 1 * card U)) round false u.2
  let p := addStep { bare round (.Cut k) .Residue count U with «public» := some u.1, voids := some v.1 } v.2
  ((p.1, u.1, v.1), p.2)
/-- The parties that know all wires of a form. -/
def knownBy (c : Program) (f : Form) : U32 := (formWires f).foldl (fun k w => k &&& (node c.plan w).known) (set (2 ^ 32 - 1))
def claim (f : Form) (c : Program) : Program :=
  addLine (head c f).ring (head c f).count f none none (some c.slot) 2
    (need c (Shaped c f ∧ (head c f).ring = .Bit ∧ (knownBy c f).val ≠ 0 ∧ Starred c f))
def tie (w : Wire) : Makes Tie := fun c =>
  (word c.plan.ties.val.length, need { c with plan.ties := snoc c.plan.ties (vec [w]) } ((wire c w).ring = .Residue ∧ (wire c w).slot.val = 0))
def factors (count ready : Usize) : Makes Factors := fun c =>
  (.Given (word c.plan.factors.val.length), { c with plan.factors := snoc c.plan.factors count
                                                     plan.factors_ready := word (max c.plan.factors_ready.val ready.val) })
/-- The count of the numbers under some factors. -/
def countOf (c : Program) : Factors → Usize
  | .Direct i _ => word (tied c.plan i.val)
  | .Given s => c.plan.factors.val[s.val]!
def numbers (j : Usize) (bits : List (Wire × U32)) (by' : Factors) (c : Program) : Program :=
  need { c with plan.numbers := snoc c.plan.numbers ⟨j, countOf c by', vec bits, by', 0#usize⟩ }
    ((∀ i a, by' = .Direct i a → a.val < q) ∧ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧ (bits.map (·.2.val)).sum < 2 ^ 23 ∧
      ∀ b ∈ bits, (wire c b.1).ring = .Bit ∧ (wire c b.1).count = countOf c by' ∧ (wire c b.1).known.val.testBit j.val)

/-! ## The link -/
/-- The last round that a tie reads. -/
def afterOf (P : Plan) : ℕ := max (max 1 P.factors_ready.val) (most (((P.ties.val.flatMap (·.val)) ++
  P.numbers.val.flatMap fun n => n.bits.val.map (·.1)).map fun w => (node P w.val).ready.val))
def ownersOf (P : Plan) : List ℕ := (List.range 32).filter fun j => ∃ n ∈ P.numbers.val, n.owner.val % 32 = j
def coin (after : ℕ) : Makes Place := fun c =>
  let a := source .All .K 1#usize c
  let b := opened ⟨vec [], some a.1, none⟩ c.plan.parties.narrow (word after) 8 a.2
  (b.1.1, b.2)
/-- The list and the rows of the tree of dealer j. -/
def dealer (after j : ℕ) (s : Sums) : Makes Dealer := do
  let P := (← get).plan
  let own := (List.range P.numbers.val.length).filter fun l => (P.numbers.val[l]!).owner.val = j
  let words := 11 + (own.map fun l => ((P.numbers.val[l]!).count.val + 63) / 64 * (P.numbers.val[l]!).bits.val.length).sum
  let d := Nat.clog 2 (64 * words)
  let r := word (after + 4)
  modify (need · ((own.map fun l => (P.numbers.val[l]!).count.val).sum ≤ 2 ^ 20))
  let _ ← listed' (word j) .K (word (d * (d + 1))) r
  let left ← given .K (word d) r 0#u32
  let right ← given .K (word d) r 0#u32
  let claims ← given .K (word d) r 0#u32
  let last ← given .K P.terms.slots r 0#u32
  modify (addLine .K (word d) ⟨vec [(left, right)], none, none⟩ (some claims) none (some 0#usize) 4)
  modify (addLine .K 1#usize ⟨vec [], some last, none⟩ none none none 5)
  pure ⟨word j, vec (own.map word), vec [s], word d, word P.steps.val.length, left, right, claims, last⟩
def link : Makes PUnit := do
  let after := afterOf (← get).plan
  let owners := ownersOf (← get).plan
  let nu ← owners.mapM fun j => do
    let v ← source (.Known (word j) 0#u32) .Residue 9#usize
    let b ← input (word j) .Bit 207#usize 1#usize
    pure (j, v, b)
  let first ← coin after
  let sums ← nu.mapM fun x => do
    let note ← told (bare (word (after + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1)))
    let k ← input (word x.1) .Bit 387#usize (word (after + 2))
    pure (x.1, (⟨0#usize, x.2.1, x.2.2, note.1, k⟩ : Sums))
  let second ← coin (after + 2)
  let dealers ← sums.mapM fun x => dealer after x.1 x.2
  modify fun c => { c with plan.link := some ⟨word after, .make 2#usize [first, second], vec dealers⟩ }

/-! ## The check -/
def upto (n b : ℕ) : ℕ := (n + b - 1) / b
/-- The lines of a ring, where all rings modulo 2^n count as one, the lanes of their stars, and their products in groups of pack lanes. -/
def linesIn (P : Plan) (ring : Ring) : List ℕ :=
  (List.range P.lines.val.length).filter fun i => (line P i).ring = ring ∨ Binary (line P i).ring ∧ Binary ring
def starsIn (P : Plan) (ring : Ring) : ℕ :=
  ((linesIn P ring).map fun i => (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val).sum
def productsIn (P : Plan) (ring : Ring) (pack : ℕ) : ℕ :=
  ((linesIn P ring).map fun i => upto (line P i).count.val pack * (line P i).form.products.val.length).sum
/-- The least count of blocks from 2 on that needs no more than left levels for n entries, or else the lesser of eight and n. -/
def cutIn (n left : ℕ) : ℕ := ((List.range' 2 (min 8 n - 2)).find? fun b => n ≤ b ^ left).getD (min 8 n)
/-- The counts until one entry is left, where left levels remain, for at most as many steps as the first argument names. Each count is at least 2, so the 64 steps that all uses allow reach one entry from up to 2^64 entries, and built programs have under 2^41. -/
def cuts : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, left, n => if 1 < n then cutIn n left :: cuts k (left - 1) (upto n (cutIn n left)) else []
def Splits (P : Plan) (small whole : Ring) (pack : ℕ) : Prop := P.parties.folds ∧ whole = .K ∧ 64 ≤ upto (productsIn P small pack) 8
def blocksIn (P : Plan) (small whole : Ring) (pack levels : ℕ) : List ℕ :=
  let n := if small = .Large then 0 else productsIn P small pack
  let w := productsIn P whole 1 + starsIn P small + if small = .Large then productsIn P small pack else 0
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < n + w then
    if Splits P small whole pack then b :: 8 :: cuts 64 (levels - 2) (pack * upto (upto n b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts 64 (levels - 1) (pack * upto n b + upto (w + 1) b)
  else []
/-- The place of level l with b blocks. -/
def level (whole : Ring) (b l : ℕ) : Makes Place := fun c => (word c.plan.steps.val.length,
  (masked (bare (word (c.plan.weighed.val + 1 + l)) .Kept whole (word (2 * b - 2)) c.plan.parties.wide) .All 0#u32 c).2)
/-- The last mask and the place that opens X. -/
def lastMask (whole : Ring) (levels : ℕ) : Makes (Wire × Place) := fun c =>
  let a := drawn .Mask .All whole 1#usize false c
  let p := told (bare (word (c.plan.weighed.val + levels + 1)) .Open whole 1#usize c.plan.parties.narrow) a.2
  ((a.1, p.1.1), p.2)
/-- The blinds in slot 0, and their copies in the next slots. -/
def blinded (whole : Ring) (count : Usize) (slots : ℕ) : Makes (Wire × List Wire) := fun c =>
  let a := drawn .Blind .All whole count false c
  let b := (List.range' 1 slots).mapM (fun s => apart .Blind whole count (word s) (some (word (a.2.plan.regions.val.length - 1)))) a.2
  ((a.1, b.1), b.2)
/-- The levels, the last mask and the blinds of one check ring with these block counts. levels is the largest number of levels of all rings. -/
def checkWith (small whole : Ring) (blocks : List ℕ) (split : Bool) (levels : ℕ) (c : Program) : Program :=
  let P := c.plan
  let places := blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c
  let last := if blocks = [] then (none, places.2) else (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)
  let rows := if blocks ≠ [] then 2 else if linesIn P small ++ linesIn P whole = [] then 0 else 1
  let tested := rows + if whole = .F ∧ P.ties.val ≠ [] then 1 else 0
  let far := rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ P.ties.val, ∃ w ∈ t.val, 0 < (node P w.val).slot.val
  if tested = 0 then last.2 else
  let b := blinded whole (word (tested * (allTargets P).length)) (if far then P.terms.slots.val - 1 else 0) last.2
  { b.2 with plan.folds := snoc b.2.plan.folds ⟨whole, vec ((linesIn P small).map word), vec ((linesIn P whole).map word),
      P.weighed, vec (blocks.map word), vec places.1, split, last.1, word tested, b.1.1, vec b.1.2, vec [], false⟩ }
/-- The check of one ring. The ring over 2^n spreads its counts over the levels. -/
def check (small whole : Ring) (pack levels : ℕ) (c : Program) : Program :=
  checkWith small whole (blocksIn c.plan small whole pack (if Binary small then levels else 0)) (decide (Splits c.plan small whole pack)) levels c
/-- The round whose coins weigh the rows. -/
def weighedOf (c : Program) : ℕ := max (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
  (most (c.plan.lines.val.map fun L => readyOf c L.form))
/-- Regions follow each other in their stream, and a copy starts where its original does. -/
def placed (l : List Region) : List Region := l.foldl (init := []) fun done G => done ++ [{ G with start := (G.copy.elim
  (word (((done.filter fun H => H.copy = none ∧ H.stream = G.stream).map fun H => blocksOf H.unit H.len.val).sum)) fun i => done[i.val]!.start) }]
/-- The stages of finish: back to slot 0, the link if there are ties, the round of the weights, the checks in the five rings, and the
places of regions and rounds. -/
def opening (c : Program) : Program := { c with slot := 0#usize, plan.own_wires := word c.plan.nodes.val.length }
def linked (c : Program) : Program := if c.plan.ties.val ≠ [] then (link c).2 else c
def weigh (c : Program) : Program := need { c with plan.weighed := word (weighedOf c) }
  (∀ L ∈ c.plan.lines.val, (Shaped { c with slot := L.slot.getD 0#usize } L.form ∧ Starred { c with slot := L.slot.getD 0#usize } L.form) ∧
    ∀ n, L.ring = .Z n → ∀ b ∈ c.wide, n.val ≤ b.val)
/-- The bits of the check ring over 2^n: those that the program names, or 41 if a row has more than 17 bits, or 17. -/
def bitsOf (c : Program) : Usize := c.wide.getD (if ∃ L ∈ c.plan.lines.val, ∃ n, L.ring = .Z n ∧ 17 < n.val then 41#usize else 17#usize)
def levelsOf (c : Program) : ℕ := max (max (max (blocksIn c.plan .Bit .K 256 0).length (blocksIn c.plan .Residue .F 11 0).length)
  (max (blocksIn c.plan (.Z (bitsOf c)) (.L (bitsOf c)) 256 0).length (blocksIn c.plan .P .Six 6 0).length))
  (blocksIn c.plan .Large .Large6 1 0).length
def checked (c : Program) : Program := check .Large .Large6 1 (levelsOf c) (check .P .Six 6 (levelsOf c)
  (check (.Z (bitsOf c)) (.L (bitsOf c)) 256 (levelsOf c) (check .Residue .F 11 (levelsOf c) (check .Bit .K 256 (levelsOf c) c))))
def roundsOf (c : Program) : ℕ := max c.plan.weighed.val (most (c.plan.steps.val.map (·.round.val)))
/-- A batch has under 65,535 rounds, and under 256 on slots. -/
def settle (c : Program) : Program :=
  need { c with plan.regions := vec (placed c.plan.regions.val)
                plan.rounds := vec ((List.range' 1 (roundsOf c)).map fun r =>
                  vec (((List.range c.plan.steps.val.length).filter fun p => (step c.plan p).round.val = r).map word)) }
    ((c.plan.terms.slots.val = 1 ∧ roundsOf c < 65535 ∨ roundsOf c < 256) ∧ c.plan.folds.val ≠ [])
def closed (c : Program) : Program := settle (checked (weigh (linked (opening c))))
/-- A source under a place of keepUnder is read modulo 2 once, and by no form but its opened square. -/
def ServeOnce (P : Plan) : Prop := ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, ∀ w, (node P a.val).op = .Low w →
  (P.nodes.val.filter (·.op = .Low w)).length = 1 ∧ ∀ L ∈ P.lines.val, w.val ∈ reads L.form →
    L.public.isSome ∧ ∃ x, L.form.products.val = [(x, x)] ∧ L.form.linear = some x ∧ L.form.star = none
/-- The plan has a list of picks, or a form from all preparers in no bundle, on bits or values modulo 2^n or at an open place modulo q. -/
def Unpacked (P : Plan) : Prop := (∃ u ∈ P.publics.val, IsPicks u) ∨ ∃ s ∈ P.steps.val, s.form.isSome ∧ s.packed = none ∧
  s.senders = P.parties.preparers ∧ (s.ring = .Bit ∨ (∃ n, s.ring = .Z n) ∨ s.ring = .Residue ∧ s.kind = .Open)
/-- Values modulo 2^n, P or the large prime do not go with zeros or with ties above slot 0. On slots neither do loose places, which also do
not go with such lists and forms. -/
def Unmixed (P : Plan) : Prop :=
  (∀ n ∈ P.nodes.val, PlainRing n.ring) ∧ (P.terms.slots.val = 1 ∨ ∀ s ∈ P.steps.val, ∀ v, s.kind ≠ .Loose v) ∨
  (∀ n ∈ P.nodes.val, n.op ≠ .Zero) ∧ (∀ t ∈ P.ties.val, ∀ w ∈ t.val, (node P w.val).slot.val = 0) ∧
    (P.terms.slots.val = 1 ∨ (∀ s ∈ P.steps.val, ∀ v, s.kind ≠ .Loose v) ∨ ¬ Unpacked P)
/-- The plan, or none if a rule is broken. Ties need numbers, and numbers need ties. -/
def finish (c : Program) : Option Plan :=
  if c.refused = false ∧ (c.plan.ties.val = [] ↔ c.plan.numbers.val = []) ∧ (closed c).refused = false ∧ ServeOnce c.plan ∧ Unmixed c.plan
  then some (closed c).plan else none
/-- The plan of a program of sources alone, whose regions read the stream release. -/
def outside (c : Program) : Option Plan :=
  if c.refused = false ∧ c.plan.steps.val = [] ∧ c.plan.lines.val = [] ∧ c.plan.ties.val = [] ∧
    (c.plan.numbers.val = [] ∧ c.plan.factors.val = [] ∧ c.plan.publics.val = []) ∧ ∀ n ∈ c.plan.nodes.val, ∃ r a, n.op = .Drawn r a ∨ n.op = .Second r a
  then some { c.plan with regions := vec (placed (c.plan.regions.val.map fun G => { G with stream := .Release })) } else none

/-! ## Programs that callers build -/
/-- w is a wire that a call has returned: it exists, and is no mask that a reply uses up. -/
def Has (c : Program) (w : ℕ) : Prop := w < c.plan.nodes.val.length ∧ ∀ s ∈ c.plan.steps.val, s.out.isSome → s.mask.map (·.val) ≠ some w
def Named (c : Program) (f : Form) : Prop := formWires f ≠ [] ∧ ∀ w ∈ reads f, Has c w
/-- The line L is the row of the place s: the same vector, less the wire that s keeps or the reply that it opens. -/
def Rowed (s : Step) (L : Line) : Prop := L.ring = s.ring ∧ L.count = s.count ∧ L.slot = some s.slot ∧
  (s.kind = .Kept ∧ L.wire = s.out ∧ L.public = none ∨ s.kind = .Open ∧ L.wire = none ∧ L.public = s.public)
inductive Call
  | turnTo (s : Usize) | output (w : Wire) | source (family : Family) (ring : Ring) (count : Usize) | paired (count : Usize)
  | given (ring : Ring) (count ready : Usize) (known : U32) | ofSet (U : U32) (count ready : Usize) | givenPublic (count ready : Usize)
  | xor (a b : Wire) | not (a : Wire) | and (a : Wire) (p : Public) | flip (a : Wire) (p : Public) | concat (l : List (Wire × Usize × Usize))
  | input (j : Usize) (ring : Ring) (count round : Usize) | keep (f : Form) (U : U32) (after : Usize)
  | «open» (f : Form) (U : U32) (after : Usize) | loose (ring : Ring) (count v : Usize) (U : U32) (round : Usize)
  | sum (U : U32) (count round : Usize) | cut (U : U32) (count : Usize) (k : Cut) (round : Usize) | claim (f : Form) | tie (w : Wire)
  | factors (count ready : Usize) | numbers (j : Usize) (bits : List (Wire × U32)) (by' : Factors)
  | sourceInAll (count : Usize) | sumOf (l : List Wire) (b : Bool) | zeros (count : Usize) | note (j count round : Usize)
  | checkRing (bits : Usize) | sourceUp (count : Usize) | sourceDown (count : Usize) | sourceSmall (count : Usize) | low (a : Wire)
  | keepUnder (f : Form) (U : U32) (after : Usize) (w : Wire) | guard (U : U32) (lean : Bool) | «seal» (on : Bool)
namespace Call
/-- What a call names exists, and its ring is one of the ten. The code refuses some other calls and panics on others, and the claims leave them out:
terms that are not valid, a slot past the last one, a width outside 1 to 41, other rings, an empty form or sum, a first lane from 2^32 on in concat, and names that no call has returned. -/
def Ok (c : Program) : Call → Prop
  | turnTo s => s.val < c.plan.terms.slots.val
  | output w | not w | tie w | low w => Has c w.val
  | source _ ring _ | given ring .. | input _ ring .. | loose ring .. => RingOk ring
  | keepUnder f _ _ w => Named c f ∧ Has c w.val
  | checkRing bits => 1 ≤ bits.val ∧ bits.val ≤ 41
  | xor a b => Has c a.val ∧ Has c b.val
  | and a p | flip a p => Has c a.val ∧ p.val < c.plan.publics.val.length
  | concat l => ∀ x ∈ l, Has c x.1.val ∧ x.2.1.val < cap
  | keep f .. | «open» f .. | claim f => Named c f
  | sumOf l _ => l ≠ [] ∧ ∀ x ∈ l, Has c x.val
  | numbers _ bits by' => (∀ b ∈ bits, Has c b.1.val) ∧ match by' with
    | .Direct i _ => i.val < c.plan.ties.val.length
    | .Given s => s.val < c.plan.factors.val.length
  | _ => True
/-- What a call adds to the size of a program. -/
def cost (c : Program) : Call → ℕ
  | source _ ring count => count.val + room ring count.val + 2
  | paired count => 2 * count.val + 4
  | given _ count r _ | ofSet _ count r | givenPublic count r | factors count r => count.val + r.val + 1
  | concat l => (l.map (·.2.2.val)).sum + l.length + 1
  | input _ ring count r | loose ring count _ _ r => count.val + room ring count.val + r.val + 5
  | keep f _ r | «open» f _ r | keepUnder f _ r _ => (f.products.val.length + 2) * ((head c f).count.val + 1) +
      room (head c f).ring (head c f).count.val + ((starWires f).map fun w => (node c.plan w).count.val).sum + r.val + 5
  | sourceUp count | sourceDown count => 2 * count.val + 4
  | sourceSmall count => 18 * (count.val + 2)
  | claim f => (f.products.val.length + 1) * ((head c f).count.val + 1) + ((starWires f).map fun w => (node c.plan w).count.val).sum
  | sum _ count r | note _ count r => count.val + r.val + 2
  | sourceInAll count => 16 * (4 * count.val + 1)
  | sumOf l _ => l.length + 1
  | zeros count => count.val + 1
  | cut _ count _ r => 32 * count.val + r.val + 3
  | numbers _ bits _ => 16 * bits.length + 1
  | _ => 1
/-- The program after a call. -/
def next (c : Program) : Call → Program
  | turnTo s => Build.turnTo s c
  | output w => Build.output w c
  | source family ring count => (Build.source family ring count c).2
  | paired count => (Build.paired count c).2
  | given ring count r known => (Build.given ring count r known c).2
  | ofSet U count r => (Build.ofSet U count r c).2
  | givenPublic count r => (Build.givenPublic count r c).2
  | xor a b => (Build.xor a b c).2
  | not a => (Build.not a c).2
  | and a p => (Build.and a p c).2
  | flip a p => (Build.flip a p c).2
  | concat l => (Build.concat l c).2
  | input j ring count r => (Build.input j ring count r c).2
  | keep f U r => (Build.keep f U r c).2
  | «open» f U r => (Build.open f U r c).2
  | loose ring count v U r => (Build.loose ring count v U r c).2
  | sum U count r => (Build.sum U count r c).2
  | cut U count k r => (Build.cut U count k r c).2
  | claim f => Build.claim f c
  | tie w => (Build.tie w c).2
  | factors count r => (Build.factors count r c).2
  | numbers j bits by' => Build.numbers j bits by' c
  | sourceInAll count => (Build.sourceInAll count c).2
  | sumOf l b => (Build.sumOf l b c).2
  | zeros count => (Build.zeros count c).2
  | note j count r => (Build.note j count r c).2
  | checkRing bits => Build.checkRing bits c
  | sourceUp count => (Build.sourceUp count c).2
  | sourceDown count => (Build.sourceDown count c).2
  | sourceSmall count => (Build.sourceSmall count c).2
  | low a => (Build.low a c).2
  | keepUnder f U r w => (Build.keepUnder f U r w c).2
  | guard U lean => Build.guard U lean c
  | «seal» on => Build.seal on c
end Call
/-- The programs that these calls and pack build from an empty one on valid terms, with a bound on their size under 2^31. A check that folds has one slot. -/
inductive Built : Program → ℕ → Prop
  | new t p m : Valid t → (t.slots.val = 1 ∨ p.folds = false) → m < 2 ^ 31 → Built (new t p) m
  | call {c n m} (x : Call) : Built c n → x.Ok c → n + x.cost c ≤ m → m < 2 ^ 31 → Built (x.next c) m
  | pack {c n} (on : Bool) : Built c n → Built (packing on c) n
/-- The call x may follow. -/
def May (c : Program) (x : Call) : Prop := ∃ n, Built c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31

/-- c' keeps the terms, the parties, all places, public vectors, lines, ties, numbers and factors of c, its wires up to the mark of
an output, and its refusal. -/
structure Extends (c c' : Program) : Prop where
  fixed : c'.plan.terms = c.plan.terms ∧ c'.plan.parties = c.plan.parties
  nodes : c.plan.nodes.val.length ≤ c'.plan.nodes.val.length ∧ ∀ w < c.plan.nodes.val.length,
    node c'.plan w = { node c.plan w with output := (node c'.plan w).output } ∧ ((node c.plan w).output → (node c'.plan w).output)
  has : ∀ w, Has c w → Has c' w
  lists : c.plan.steps.val <+: c'.plan.steps.val ∧ c.plan.publics.val <+: c'.plan.publics.val ∧ c.plan.lines.val <+: c'.plan.lines.val ∧
    c.plan.ties.val <+: c'.plan.ties.val ∧ c.plan.numbers.val <+: c'.plan.numbers.val ∧ c.plan.factors.val <+: c'.plan.factors.val
  regions : c.plan.regions.val.length ≤ c'.plan.regions.val.length ∧ ∀ r < c.plan.regions.val.length,
    (region c'.plan r).stream = (region c.plan r).stream ∧ (region c'.plan r).family = (region c.plan r).family
  refused : c'.refused = false → c.refused = false

end Refine.SeedEngine.Batch.Build
