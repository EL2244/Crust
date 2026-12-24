import Refine.Yedoma.Statement.Builder
import Refine.Yedoma.Statement.Lines
import Rust.YedomaEngine.Funs.Deal
/-! # Dealers, their numbers and the words of lines

Section 5 of specs/yedoma.md. An *entry* holds the numbers under one word of a run of groups. A dealer enters its entries
as one vector of inputs for each slot, modulus and time, a *bin*. The holders outside a set of leaders enter theirs under that set. -/
noncomputable section
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine.program (Wire Ring Family)
open yedoma.deal (Late)
open Refine.SeedEngine (bit Words64)
open Common (q)

/-- A dealer with its bin and the first lane there, or the holders outside a set. -/
inductive Owner | dealer (j bin first : ℕ) | outside (U : U32)
structure Entry where (owner : Owner) (count bitSlot slot : ℕ) (long late : Bool) (source side : Option Wire) (bits : List Wire)
structure Bin where (owner slot : ℕ) (long late : Bool) (count : ℕ) (entries : List ℕ) (inputs : List Wire)
/-- The least number of lines, the slot of the residues, and the turn of the dealers unless they take turns. -/
structure Pool where (lines slot : ℕ) (turn : Option ℕ)
/-- A run of lanes: an entry, its first lane and a count. -/
abbrev Lanes := ℕ × ℕ × ℕ
/-- Lines in groups, the first group and the groups of each pool, and the runs of lanes of each word. -/
structure Lines where (long : Bool) (groups each : ℕ) (pools : List (ℕ × ℕ)) (words : List (List Lanes))
structure Dealing where (code : Code) (preparers : U32) (turn : ℕ) (entries : List Entry) (bins : List Bin)
instance : Inhabited Entry := ⟨⟨.outside 0#u32, 0, 0, 0, false, false, none, none, []⟩⟩
instance : Inhabited Pool := ⟨⟨0, 0, none⟩⟩
instance : Inhabited Bin := ⟨⟨0, 0, false, false, 0, [], []⟩⟩

/-- The ring, the digits and the modulus, modulo q or p. -/
def ringOf (long : Bool) : Ring := if long then .Residue else .Short
def width (long : Bool) : ℕ := if long then 23 else 10
def modulusOf (long : Bool) : ℕ := if long then q else 1021
def upto (a b : ℕ) : ℕ := (a + b - 1) / b

/-! ## Lanes and planes -/
def Lines.count (L : Lines) : ℕ := L.groups * L.each
/-- The lane of line i of a pool. -/
def Lines.lane (L : Lines) (pool i : ℕ) : ℕ := i / L.pools[pool]!.2 * L.groups + L.pools[pool]!.1 + i % L.pools[pool]!.2
/-- The runs of a word that cover the lanes of run, where the word starts at lane a. -/
def cover (run : ℕ × ℕ) : List Lanes → ℕ → List Lanes
  | [], _ => []
  | x :: rest, a =>
    let start := max run.1 a
    let stop := min (run.1 + run.2) (a + x.2.2)
    (if start < stop then [(x.1, x.2.1 + start - a, stop - start)] else []) ++ cover run rest (a + x.2.2)
/-- The lanes in another order: these runs follow each other. -/
def Lines.reorder (L : Lines) (runs : List (ℕ × ℕ)) : Lines := { L with words := L.words.map fun w => runs.flatMap (cover · w 0) }
/-- Bit b of each value. -/
def plane (values : List ℕ) (b : ℕ) : List U64 := packed (upto values.length 64) fun i => (values.getD i 0).testBit b
/-- Value i takes the weight if bit i is set. -/
def addPlane (values : List ℕ) (bits : List U64) (weight : ℕ) : List ℕ :=
  values.mapIdx fun i x => (x + if bit bits i then weight else 0) % 2 ^ 32

namespace Dealing
variable (D : Dealing)
def new (k : Code) (preparers : U32) : Dealing := ⟨k, preparers, 0, [], []⟩
/-- Puts the next entry into the last bin of dealer j that has no inputs yet, for this slot, modulus and
time, or into a new one. -/
def file (j : ℕ) (e : Entry) : Owner × List Bin :=
  let fits := (List.range D.bins.length).filter fun i =>
    let b := D.bins[i]!
    b.owner = j ∧ b.slot = e.bitSlot ∧ b.long = e.long ∧ b.late = e.late ∧ b.inputs = []
  let i := fits.getLast?.getD D.bins.length
  let bins := if i = D.bins.length then D.bins ++ [⟨j, e.bitSlot, e.long, e.late, 0, [], []⟩] else D.bins
  (.dealer j i bins[i]!.count,
    bins.set i { bins[i]! with count := bins[i]!.count + e.count, entries := bins[i]!.entries ++ [D.entries.length] })
/-- All counts and lengths lie under the cap. -/
def Small : Prop := D.turn < lanes ∧ D.entries.length < lanes ∧ D.bins.length < lanes ∧ ∀ b ∈ D.bins, b.count < lanes ∧ b.entries.length < lanes
/-- The dealer under word w and line i, or none for the set of the leaders. -/
def dealerOf (dealers : List ℕ) (w i : ℕ) : Option ℕ := match D.code with
  | .leaders _ => dealers[w]?
  | .circulant _ => dealers[i]?
/-- The runs into which a pool with this many groups is cut. -/
def parts (groups : ℕ) (named : Bool) : ℕ :=
  if 0 < groups ∧ (named ∨ D.code.dealers = card D.preparers) then 1 else min (upto groups 64) (card D.preparers)
/-- The turn of the next run of a pool. -/
def nextTurn : Option ℕ → ℕ × Dealing
  | some t => (t, D)
  | none => if D.code.dealers = card D.preparers then (0, D) else (D.turn % card D.preparers, { D with turn := D.turn + 1 })
/-- Whether holder me knows the numbers of an entry. -/
def _root_.Refine.Yedoma.Deal.Entry.Knows (e : Entry) (me : ℕ) : Prop := match e.owner with
  | .dealer j .. => j = me
  | .outside U => ¬ U.val.testBit me
/-- Digit d on a run of lanes. -/
def part (d : ℕ) (x : Lanes) : Option (Run Wire) := do
  let e ← D.entries[x.1]?
  match e.owner with
  | .dealer _ b first => if first + x.2.1 < lanes then (·, first + x.2.1, x.2.2) <$> (← D.bins[b]?).inputs[d]? else none
  | .outside _ => (·, x.2) <$> e.bits[d]?

/-- The sets whose seeds give the residues: those without the dealer that hold U, or U alone. -/
def family (dealer : Option ℕ) (U : U32) : Family := dealer.elim (.One U) fun j => .Known (word j) U

variable [X : Engine]
open Builder (Makes on turnTo)
/-- A new entry, with residues if drawn is set. U holds the earlier leaders. -/
def add (dealer : Option ℕ) (U : U32) (e : Entry) (drawn : Bool) : Makes Dealing := do
  turnTo e.slot
  let source ← if drawn then some <$> on (Build.source (family dealer U) (ringOf e.long) e.count) else pure none
  let (owner, bins) := dealer.elim (e.owner, D.bins) (D.file · e)
  let D := { D with entries := D.entries ++ [{ e with owner, source }], bins }
  need D.Small
  pure D
/-- The entries of one run, word by word and dealer by dealer. Late are all, or those of the word that absorbs. -/
def run (turn count bitSlot slot : ℕ) (long : Bool) (late : Late) : Makes (List ℕ × Dealing) := do
  need (0 < card D.preparers ∧ turn < lanes)
  let dealers := inTurn D.preparers turn D.code.dealers
  let each := D.code.lines
  (List.range (D.code.words * each)).foldlM (init := ([], D)) fun (out, D') k => do
    let U := setOf (dealers.take (min k D.code.leadersOf))
    let waits := late = .All ∨ late = .First ∧ k / each = D.code.leadersOf
    let D' ← D'.add (D.dealerOf dealers (k / each) (k % each)) U ⟨.outside U, count, bitSlot, slot, long, waits, none, none, []⟩ (late ≠ .All)
    pure (out ++ [D'.entries.length - 1], D')
/-- The runs of a pool, each with its entries and groups. -/
def pool (bitSlot : ℕ) (long : Bool) (late : Late) (p : Pool) : Makes (List (List ℕ × ℕ) × Dealing) := do
  need (p.lines < lanes)
  let groups := upto p.lines D.code.lines
  let parts := D.parts groups p.turn.isSome
  (List.range parts).foldlM (init := ([], D)) fun (runs, D) k => do
    let count := groups * (k + 1) / parts - groups * k / parts
    let (turn, D) := D.nextTurn p.turn
    let (entries, D) ← D.run turn count bitSlot p.slot long late
    pure (runs ++ [(entries, count)], D)
/-- Lines whose bits lie in a slot. Word w lists its runs dealer by dealer and run by run. -/
def lines (slot : ℕ) (long : Bool) (pools : List Pool) (late : Late) : Makes (Lines × Dealing) := do
  let each := D.code.lines
  let (runs, spans, groups, D') ← pools.foldlM (init := ([], [], 0, D)) fun (runs, spans, groups, D) p => do
    let (more, D) ← D.pool slot long late p
    need (groups < lanes)
    pure (runs ++ more, spans ++ [(groups, upto p.lines each)], groups + upto p.lines each, D)
  pure (⟨long, groups, each, spans, (List.range D.code.words).map fun w => (List.range (each * runs.length)).map fun k =>
    (runs[k % runs.length]!.1[w * each + k / runs.length]!, 0, runs[k % runs.length]!.2)⟩, D')
/-- The bits of a set's numbers, or the side of a dealer's ties. -/
def openEntry (round : ℕ) (e : Entry) : Makes Entry := match e.owner with
  | .outside U => do
    turnTo e.bitSlot
    pure { e with bits := ← (List.range (width e.long)).mapM fun _ => on (Build.ofSet U e.count (round - 1)) }
  | _ => if e.late then do
      turnTo e.slot
      pure { e with side := ← on (Build.given (ringOf e.long) e.count (round - 1)) }
    else pure { e with side := e.source }
/-- The inputs, ties and numbers of a bin. -/
def openBin (round : ℕ) (b : Bin) : Makes Bin := do
  turnTo b.slot
  let inputs ← (List.range (width b.long)).mapM fun _ => on (Build.input b.owner .Bit b.count round)
  let tie ← on (Build.tieParts ((← b.entries.mapM (entry D.entries)).filterMap (·.side)))
  on (Build.numbers b.owner inputs tie)
  pure { b with inputs }
/-- Opens all early or all late entries and bins, with the inputs in this round. -/
def «open» (late : Bool) (round : ℕ) : Makes Dealing := do
  need (1 ≤ round)
  let D := { D with entries := ← D.entries.mapM fun e => if e.late = late ∧ e.side = none ∧ e.bits = [] then openEntry round e else pure e }
  pure { D with bins := ← D.bins.mapM fun b => if b.late = late ∧ b.inputs = [] then D.openBin round b else pure b }
/-- Digit d of a word. -/
def digit (word : List Lanes) (d : ℕ) : Makes Wire := do
  let parts ← (word.mapM (D.part d) : Option _)
  match parts with
  | [x] => if x.2.2 = (← on (Build.count x.1)) then pure x.1 else on (Build.concat [x])
  | _ => on (Build.concat parts)
/-- The words of lines, digit by digit, in the present slot. -/
def words (L : Lines) : Makes (List (List Wire)) := L.words.mapM fun w => (List.range (width L.long)).mapM (D.digit w)

/-! ## What a party reads and gives -/
open Play
/-- The points of the residues on a run, or with values those that the party knows, or zeros. -/
def piece (long values : Bool) (x : Lanes) : Plays (List ℕ) := do
  let all ← (← entry D.entries x.1).source.elim (pure []) fun w =>
    if values then knownResidues (modulusOf long) w else residues (modulusOf long) w
  need (all = [] ∨ x.2.1 + x.2.2 ≤ all.length)
  pure (if all = [] then .replicate x.2.2 0 else (all.drop x.2.1).take x.2.2)
def word (L : Lines) (w : ℕ) (values : Bool) : Plays (List ℕ) := do
  let runs ← entry L.words w
  need ((runs.map (·.2.2)).sum = L.count ∧ L.count < lanes)
  List.flatten <$> runs.mapM (D.piece L.long values)
/-- The points of the sums of all lines. -/
def mixed (L : Lines) : Plays (List ℕ) := do
  let all ← (List.range L.words.length).mapM (D.word L · false)
  need (L.words.length = D.code.words ∧ L.each = D.code.lines)
  pure (D.code.mix all (modulusOf L.long))
/-- An empty list of late numbers for each entry. -/
def blank : List (List ℕ) := D.entries.map fun _ => []
/-- The numbers of entry i: its residues if it is early, and else those that late lists. -/
def numbers (late : List (List ℕ)) (i : ℕ) : Plays (List ℕ) := do
  let e ← entry D.entries i
  match e.source, e.late with
  | some w, false => knownResidues (modulusOf e.long) w
  | _, _ => entry late i
/-- Enters numbers digit by digit. -/
def enterDigits (digits : List Wire) (values : List ℕ) : Plays Unit := do
  need (digits.length ≤ 32 ∧ values.length < lanes)
  digits.zipIdx.forM fun x => enterBits x.1 (plane values x.2)
/-- Enters the early or the late numbers that holder me knows. -/
def enter (me : ℕ) (late : Bool) (all : List (List ℕ)) : Plays Unit := do
  need (me < 32)
  D.bins.forM fun b => if b.owner = me ∧ b.late = late then do
    enterDigits b.inputs (← b.entries.mapM (D.numbers all)).flatten else pure ()
  D.entries.zipIdx.forM fun x => if x.1.late = late ∧ x.1.bits ≠ [] ∧ x.1.Knows me then do
    enterDigits x.1.bits (← D.numbers all x.2) else pure ()
/-- The sum with a public residue in each lane. -/
def moved (a b : List ℕ) : Plays (List ℕ) := do
  need (a.length ≤ b.length)
  pure (List.zipWith (fun x y => (x + y) % q) a b)
/-- The new numbers of entry i with the residues w, if the party knows them. -/
def note (knows : Prop) (i : ℕ) (w : Wire) (here : List ℕ) (all : List (List ℕ)) : Plays (List (List ℕ)) :=
  if knows then do
    need (i < all.length)
    all.set i <$> moved (← knownResidues q w) here
  else pure all
/-- Entry i absorbs a public residue on each lane. -/
def shift (me i : ℕ) (here : List ℕ) (all : List (List ℕ)) : Plays (List (List ℕ)) := do
  let e ← entry D.entries i
  e.source.elim (pure all) fun w => do
    let all ← note (e.Knows me) i w here all
    e.side.forM fun side => do giveResidues side (← moved (← residues q w) here)
    pure all
/-- Lines absorb a public residue on each lane: the party gives the sides of their late ties, and notes the numbers that it knows. -/
def absorb (me : ℕ) (L : Lines) (by' : List ℕ) (all : List (List ℕ)) : Plays (List (List ℕ)) := do
  let runs ← entry L.words D.code.leadersOf
  need (me < 32 ∧ (runs.map (·.2.2)).sum ≤ by'.length ∧ ∀ x ∈ by', x < q)
  Prod.fst <$> runs.foldlM (init := (all, 0)) fun (all, a) x => do
    pure (← D.shift me x.1 ((by'.drop a).take x.2.2) all, a + x.2.2)
end Dealing

/-! ## Readings of the code's values -/
def Owner.of : deal.Owner → Owner
  | .Dealer j b a => .dealer j.val b.val a.val
  | .Outside U => .outside U
def Entry.of (e : deal.Entry) : Entry := ⟨.of e.owner, e.count.val, e.slots.1.val, e.slots.2.val, e.long, e.late, e.source, e.side, e.bits.val⟩
def Bin.of (b : deal.Bin) : Bin := ⟨b.owner.val, b.slot.val, b.long, b.late, b.count.val, nats b.entries.val, b.inputs.val⟩
def Pool.of (p : deal.Pool) : Pool := ⟨p.lines.val, p.slot.val, p.turn.map (·.val)⟩
def pairs (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)
def Lines.of (l : deal.Lines) : Lines :=
  ⟨l.long, l.groups.val, l.each.val, pairs l.pools.val, l.words.val.map (·.val.map fun x => (x.1.val, x.2.1.val, x.2.2.val))⟩
/-- The dealing of the code reads as D, whose code is one of the table or one of the four further codes. -/
def IsDealing (d : deal.Dealing) (D : Dealing) : Prop := IsCode d.code D.code ∧ D.code.Known ∧ D.Small ∧
  D = ⟨D.code, d.preparers, d.turn.val, d.entries.val.map .of, d.bins.val.map .of⟩
abbrev Secrets := zeroize.Zeroizing (alloc.vec.Vec U32)
def secret (x : Secrets) : List ℕ := nats x.val.val
def secrets (l : List Secrets) : List (List ℕ) := l.map secret

/-- **The calls that need no engine.** -/
def OnLanes : Prop := Words64 →
  (∀ l : deal.Lines, let L := Lines.of l
    (L.count ≤ Usize.max → deal.Lines.count l ⦃ r => r.val = L.count ⦄) ∧
    (∀ p i : Usize, p.val < L.pools.length → 0 < L.pools[p.val]!.2 → L.lane p.val i.val ≤ Usize.max →
      deal.Lines.lane l p i ⦃ r => r.val = L.lane p.val i.val ⦄) ∧
    ∀ runs : Slice (Usize × Usize), runs.val.length < lanes → (∀ x ∈ pairs runs.val, x.1 < lanes ∧ x.2 < lanes) →
      (∀ w ∈ L.words, w.length < lanes ∧ ∀ x ∈ w, x.2.1 < lanes ∧ x.2.2 < lanes) →
      deal.Lines.reorder l runs ⦃ r => Lines.of r = L.reorder (pairs runs.val) ⦄) ∧
  (∀ l : Slice Wire, l.val.length ≤ 32 → deal.weighed l ⦃ r => r.val = l.val.zipIdx.map fun x => (x.1, word32 (2 ^ x.2)) ⦄) ∧
  (∀ (v : Slice U32) (n : Usize), v.val.length < lanes → n.val ≤ 32 →
    deal.planes v n ⦃ r => columnsOf r.val = (List.range n.val).map (plane (nats v.val)) ⦄) ∧
  (∀ (v : Slice U32) (b : Slice U64) (k : U32), v.val.length < lanes → upto v.val.length 64 ≤ b.val.length →
    deal.add_plane v b k ⦃ r => nats r.val = addPlane (nats v.val) b.val k.val ⦄) ∧
  (∀ c k U, IsCode c k → k.Known → deal.Dealing.new c U ⦃ d => IsDealing d (.new k U) ⦄) ∧ ∀ d D, IsDealing d D →
    deal.Dealing.blank d ⦃ r => secrets r.val = D.blank ⦄ ∧
    ∀ i me : Usize, i.val < D.entries.length → me.val < 32 → deal.Dealing.knows d i me ⦃ b => (b = true ↔ D.entries[i.val]!.Knows me.val) ⦄

/-- **The code follows the steps that build.** -/
def DealBuilds : Prop := Words64 → ∀ [Engine] d D, IsDealing d D → ∀ c : gates.Builder,
  (∀ (s : Usize) long (pools : Slice deal.Pool) late, pools.val.length < lanes →
    ∀ a b, D.lines s.val long (pools.val.map .of) late (.of c) = some (a, b) →
      deal.Dealing.lines d c s long pools late ⦃ l d' c' => Lines.of l = a.1 ∧ IsDealing d' a.2 ∧ IsBuilder c' b ⦄) ∧
  (∀ late (r : Usize), Follows (deal.Dealing.open d c late r) (D.open late r.val (.of c)) IsDealing IsBuilder) ∧
  ∀ l, Follows (deal.Dealing.words d c l) (D.words (.of l) (.of c)) (columnsOf ·.val = ·) IsBuilder

/-- **The code follows the steps on a run.** -/
def DealPlays : Prop := Words64 → ∀ [X : Engine] d D, IsDealing d D → ∀ (r : X.Run) (l : deal.Lines) (me : Usize) (all : Slice Secrets),
  (∀ (w : Usize) values, Tells (deal.Dealing.word d r l w values) (D.word (.of l) w.val values r) (secret · = ·.1)) ∧
  Tells (deal.Dealing.mixed d r l) (D.mixed (.of l) r) (secret · = ·.1) ∧
  (∀ late, Moves (deal.Dealing.enter d r me late all) (D.enter me.val late (secrets all.val) r) Eq) ∧
  ∀ (shift : Slice U32) a r', D.absorb me.val (.of l) (nats shift.val) (secrets all.val) r = some (a, r') →
    deal.Dealing.absorb d r me l shift all ⦃ x y => x = r' ∧ secrets y.val = a ⦄

end Refine.Yedoma.Deal
