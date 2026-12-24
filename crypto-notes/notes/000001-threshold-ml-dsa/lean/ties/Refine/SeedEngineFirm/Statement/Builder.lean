import Refine.SeedEngineFirm.Statement.Plans
/-! # The builder of firm batches, runs and audits

Sections 3 to 5 of specs/exact-robust.md and section 2 of specs/frazil-robust.md. Calls that are not named here are those of
Build, Follow and Runs. -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open seed_engine.program.audit (Taken)
open Build (word set ruled vec snoc Makes card most need wire one addNode addShown bare addLine told head upto cuts opening Panel Starred Binary)
open Full (apart lone levels least later settle place filed lineWires everyLine formed)

/-! ## The start -/
/-- f on the firm part of a program. -/
def onFirm (f : firm.Firm → firm.Firm) (c : Program) : Program := { c with plan.firm := c.plan.firm.map f }
/-- An empty program among U, which starts as after follow. It asks for 3f + 1 holders, f + 1 slots and more than 2f senders. -/
def among (t : keys.Terms) (U : U32) (run : Bool) : Program :=
  let f := t.f.val
  let narrow := if run then U else set (((listed U.val).take (f + 1)).map (2 ^ ·)).sum
  { Build.new t ⟨U, 0#u32, U, narrow, decide (card U ≤ 3 * f)⟩ with
    plan.run := run, follows := true, packs := !run
    plan.firm := some ⟨word (max (card U - 2 * f) 1), vec [], false, vec [], vec [], vec [], vec [], 0#usize, (0#usize, 0#usize)⟩
    refused := !decide (t.n.val = 3 * f + 1 ∧ t.slots.val = f + 1 ∧ U.val < 2 ^ t.n.val ∧ 2 * f < card U) }
/-- A batch, where each preparer notes its lock in round 1, a run and an audit. -/
def batch (t : keys.Terms) (U : U32) : Program :=
  let a := (listed U.val).mapM (m := Makes) (fun j => told (bare 1#usize (.Note (word j)) .Bit 512#usize (one (word j)))) (among t U false)
  onFirm ({ · with locks := vec (a.1.map (·.1)) }) a.2
def run (t : keys.Terms) (U : U32) : Program := among t U true
def audit (t : keys.Terms) (U : U32) : Program := onFirm ({ · with audit := true }) (among t U true)

/-! ## Places -/
/-- A batch of M preparers packs in the slots under M - 2f, if these are two or more. -/
def Spans (c : Program) (s : Usize) : Prop := c.plan.run ∨ 1 < span c.plan ∧ s.val < span c.plan
/-- The call x for a place in slot s, where packing is off if s lies past these slots. -/
def spanned {α : Type} (s : Usize) (x : Makes α) : Makes α := fun c =>
  let a := x { c with packs := c.packs && decide (Spans c s) }
  (a.1, { a.2 with packs := c.packs })
/-- The call x on a form, after the wires of its star and under the rules on stars. -/
def starred {α : Type} (f : Form) (U : U32) (after : Usize) (x : Usize → Makes α) : Makes α := fun c =>
  spanned (head c f).slot (x (word (max after.val (most ((starWires f).map fun w => (node c.plan w).ready.val)))))
    (need c (Starred c f ∧ (f.star.isSome → Panel c U True)))
def «open» (f : Form) (U : U32) (after : Usize) : Makes Public := starred f U after (Full.open f U)
def keep (f : Form) (U : U32) (after : Usize) : Makes Wire := starred f U after (Full.keep f U)
def keepIn (f : Form) (U : U32) (after : Usize) (also : U32) : Makes (alloc.vec.Vec Wire) := starred f U after (Full.keepIn f U · also)
/-- A kept place on bits, whose mask is the low bit of the drawn wire w. -/
def keepUnder (f : Form) (U : U32) (after : Usize) (w : Wire) : Makes (Wire × Public) := starred f U after fun after c =>
  let s := Full.sends c .Kept f U after
  let a := Build.low w (need c (Full.Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Full.Lies c s ∧ s.ring = .Bit ∧ c.slot = s.slot ∧
    (wire c w).count = s.count ∧ ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b))
  let o := addNode ⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩ a.2
  let p := told { s with mask := some a.1, out := some o.1, read := true } o.2
  ((o.1, p.1.2), addLine s.ring s.count f (some o.1) none (some s.slot) 0 p.2)
def keepDot (d : Dot) (U : U32) (after : Usize) : Makes Wire := fun c => spanned (wire c d.left.wire).slot (Full.keepDot d U after) c
def openDot (d : Dot) (a : Option Wire) (U : U32) (after : Usize) : Makes Public := fun c =>
  spanned (wire c d.left.wire).slot (Full.openDot d a U after) c
def openParts (l : List Wire) (U : U32) (after : Usize) : Makes Public := fun c => Full.openParts l U after (need c (LaneRing (wire c l[0]!).ring))
/-- The inner dot may be kept in the round of the early place. -/
def late (e : Usize) (after : Usize) : Makes Wire := fun c =>
  let a := c.growth.ahead.val[e.val]!
  let s := step c.plan a.place.val
  let Y := keepDot a.inner c.plan.parties.preparers (word (max after.val (s.round.val - 1))) (need
    { c with slot := s.slot, growth.ahead := vec (c.growth.ahead.val.set e.val { a with kept := true }) } (a.kept = false ∧ a.«name» = c.«name».1))
  (Y.1, Full.addRow ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, ruled 39 ||| a.rule,
    some { a.dot with right.wire := Y.1 }, vec [], 0#usize⟩ { Y.2 with slot := c.slot })
/-- An open place of residues in a run, whose senders send their points as they are. -/
def bareOpen (w : Wire) (U : U32) (after : Usize) : Makes Public := fun c =>
  let a := Full.opened (lone (some w)) U after 1 { need c (c.plan.run ∧ (wire c w).ring = .Residue) with packs := false }
  (a.1.2, onFirm (fun F => { F with bare := snoc F.bare a.1.1 }) { a.2 with packs := c.packs })

/-! ## Sources, ties, marks and copies -/
/-- Values modulo 2^n take all sets. -/
def source (family : Family) (ring : Ring) (count : Usize) : Makes Wire := fun c =>
  Full.source family ring count (need c (family = .All ∨ ¬ Binary ring))
/-- A source in the present slot, and the same values in further slots. -/
def sourceIn (family : Family) (ring : Ring) (count : Usize) (slots : U32) : Makes (alloc.vec.Vec Wire) := fun c =>
  let fits := slots.val < 2 ^ c.plan.terms.slots.val ∧ ¬ slots.val.testBit c.slot.val
  let a := Full.drawnIn .Source family ring count (if fits then slots else 0#u32) false (need c (fits ∧ LaneRing ring))
  (vec a.1, a.2)
/-- Ties on a given side, which the caller gives as μ plus the reply of the sum place p. -/
def tieSum (side : Wire) (p : Place) (μ : Wire) : Makes Tie := fun c =>
  let s := step c.plan p.val; let a := wire c side; let b := wire c μ
  let t := Build.tie side (need c (s.kind = .Sum ∧ a.op = .Given ∧ (∃ G i, b.op = .Drawn G i) ∧ b.ring = .Residue ∧ a.count = s.count ∧
    b.count = s.count ∧ b.slot.val = 0 ∧ s.round.val ≤ a.ready.val))
  (t.1, onFirm (fun F => { F with summed := snoc F.summed ⟨t.1, p, μ⟩ }) t.2)
/-- Public bytes after the places of one reply of a run. -/
def append (round bytes : Usize) (c : Program) : Program := onFirm ({ · with appended := (round, bytes) })
  (need c (c.plan.run ∧ 0 < round.val ∧ 0 < bytes.val ∧ ∀ F ∈ c.plan.firm, F.appended = (0#usize, 0#usize)))
def tag (rule : U64) (c : Program) : Program :=
  { onFirm (fun F => { F with tallies := later c.growth.tallies.val (fun k => { k with rule := k.rule ||| rule }) F.tallies }) (Full.tag rule c) with
    growth.tallies := word (tallies c.plan).length }
/-- A step on the program and on what it has taken from one run. -/
abbrev Copies := StateM (Program × Taken)
/-- The copy of wire w of the plan P, which is made at its first use. -/
def copyWire (P : Plan) (w : Wire) : Copies Wire := fun (c, t) => match t.wires.val.find? (·.1 = w) with
  | some a => (a.2, c, t)
  | none => let n := node P w.val; let out := word c.plan.nodes.val.length
    (out, { c with plan.nodes := snoc c.plan.nodes ⟨n.ring, n.count, 0#usize, 0#u32, false, n.slot, false, .Given⟩ },
      { t with wires := snoc t.wires (w, out) })
/-- Adds line i of P on such copies. -/
def importLine (P : Plan) (i : ℕ) : Copies Unit := do
  let L := line P i
  let products ← L.form.products.val.mapM fun p => do return (← copyWire P p.1, ← copyWire P p.2)
  let linear ← L.form.linear.mapM (copyWire P)
  let wire ← L.wire.mapM (copyWire P)
  let dot ← L.dot.mapM fun d => do
    let a ← copyWire P d.left.wire
    let b ← copyWire P d.right.wire
    return { d with left.wire := a, right.wire := b }
  let parts ← L.parts.val.mapM (copyWire P)
  let shown ← L.public.mapM fun u => (fun (c, t) => let a := addShown L.ring L.count 0#usize true c
    (a.1, a.2, { t with publics := snoc t.publics (u, a.1) }) : Copies Public)
  modify fun (c, t) => ({ c with plan.lines := snoc c.plan.lines { L with
    form := { L.form with products := vec products, linear }, wire, dot, parts := vec parts, «public» := shown } }, t)

/-! ## A check with its tally -/
/-- The three rings of Follow, and that over 2^n in the bits that the caller has named. -/
def rings (c : Program) : List (Ring × Ring × ℕ) := Full.rings ++ [(.Z (c.wide.getD 1#usize), .L (c.wide.getD 1#usize), 256)]
section
variable (P : Plan) (lines : List ℕ) (after : ℕ) (all : List (Ring × Ring × ℕ)) (R : Ring × Ring × ℕ)
/-- Those of the lines that lie in slot s and in a ring, where all rings modulo 2^n count as one. -/
def inSlot (s : ℕ) (ring : Ring) : List ℕ := lines.filter fun i =>
  (line P i).slot.elim 0 (·.val) = s ∧ ((line P i).ring = ring ∨ Binary (line P i).ring ∧ Binary ring)
def bySlot (ring : Ring) : List ℕ := (List.range P.terms.slots.val).flatMap (inSlot P lines · ring)
def linesOf : List ℕ := bySlot P lines R.1 ++ bySlot P lines R.2.1
/-- The greatest counts of groups and of whole products in a slot. A star gives the lanes of its second wire. -/
def groups : ℕ := most ((List.range P.terms.slots.val).map fun s =>
  ((inSlot P lines s R.1).map fun i => upto (line P i).count.val R.2.2 * (line P i).form.products.val.length).sum)
def singles : ℕ := most ((List.range P.terms.slots.val).map fun s =>
  ((inSlot P lines s R.1).map fun i => (line P i).form.star.elim 0 (fun a => (node P a.2.val).count.val) +
    (line P i).dot.elim 0 fun d => d.inner.val * d.outer.val).sum +
  ((inSlot P lines s R.2.1).map fun i => (line P i).count.val * (line P i).form.products.val.length).sum)
def Splits : Prop := P.parties.folds ∧ R.2.1 = .K ∧ 64 ≤ upto (groups P lines R) 8
def eights : List ℕ :=
  let n := groups P lines R
  let w := singles P lines R
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < n + w then
    if Splits P lines R then b :: 8 :: cuts 64 0 (R.2.2 * upto (upto n b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts 64 0 (R.2.2 * upto n b + upto (w + 1) b)
  else []
/-- The last round after which a wire or reply of line i stands, and the same for the lines of a ring, or after if this is later. -/
def standing (i : ℕ) : ℕ := most ((lineWires (line P i) ++ starWires (line P i).form).map (fun w => (node P w).ready.val) ++
  (line P i).public.toList.map fun u => (shown P u.val).ready.val)
def stands : ℕ := max after (most ((linesOf P lines R).map (standing P)))
/-- A ring of a run with levels and whole products alone. -/
def Single : Prop := P.run ∧ groups P lines R = 0 ∧ eights P lines R ≠ []
def fewest : List ℕ := if Single P lines R then least (singles P lines R) 0 else eights P lines R
/-- The rings with lines or ties, and the rounds of Open and of the commit. -/
def taking : List (Ring × Ring × ℕ) := all.filter fun R => linesOf P lines R ≠ [] ∨ ∃ i, GapIn P R.2.1 i
def openRound : ℕ := most (all.map fun R => if fewest P lines R = [] then 0 else stands P lines after R + (fewest P lines R).length + 1)
def commitRound : ℕ := max (openRound P lines after all) (most ((taking P lines all).map (stands P lines after))) + 1
def counts : List ℕ := if Single P lines R then least (singles P lines R) (openRound P lines after all - 1 - stands P lines after R)
  else eights P lines R
end
/-- One blind from the same pieces in each slot with a part, or none at all. -/
def blinds (ring : Ring) (Part : ℕ → Prop) : Makes (List (Option Wire)) := fun c =>
  let first := c.plan.regions.val.length
  (List.range (if ∃ s, Part s then c.plan.terms.slots.val else 0)).mapM (m := Makes) (fun s d => if Part s then
    let a := apart .Blind ring 1#usize (word s) (if first < d.plan.regions.val.length then some (word first) else none) d; (some a.1, a.2)
    else (none, d)) c
/-- x_0, the place that opens X and the blind of X - x in slot s. -/
def last (ring : Ring) (round s : ℕ) : Makes Last := fun c =>
  let m := apart .Mask ring 1#usize (word s) none c
  let p := told { bare (word round) .Open ring 1#usize c.plan.parties.narrow with slot := word s } m.2
  let b := apart .Blind ring 1#usize (word s) none p.2
  (⟨word s, m.1, p.1.1, b.1⟩, b.2)
/-- The levels, the last masks and the blinds of one ring. -/
def test (P : Plan) (lines : List ℕ) (after : ℕ) (all : List (Ring × Ring × ℕ)) (R : Ring × Ring × ℕ) : Makes Test := fun c =>
  let l := counts P lines after all R
  let «open» := openRound P lines after all
  let weighed := if P.run then if l = [] then commitRound P lines after all - 1 else «open» - 1 - l.length else after
  let places := levels R.2.1 P.parties.wide l weighed c
  let lasts := ((List.range P.terms.slots.val).filter fun s => l ≠ [] ∧ ∃ i ∈ linesOf P lines R,
    Slots.Multiplies (line P i) ∧ (line P i).slot.elim 0 (·.val) = s).mapM (m := Makes) (last R.2.1 «open») places.2
  let rows := blinds R.2.1 (fun s => (∃ i ∈ linesOf P lines R, PartIn P (line P i) s) ∨ s = 0 ∧ l ≠ []) lasts.2
  let gap := blinds R.2.1 (GapPart P R.2.1) rows.2
  (⟨R.2.1, vec ((bySlot P lines R.1).map word), vec ((bySlot P lines R.2.1).map word), word weighed, vec (l.map word),
    decide (Splits P lines R), vec places.1, vec lasts.1, vec rows.1, vec gap.1⟩, gap.2)
/-- The check of these lines. No round serves two tallies. -/
def tallied (lines : List ℕ) (after : ℕ) : Makes Usize := fun c =>
  let P := c.plan
  let all := rings c
  let commit := commitRound P lines after all
  let a := (taking P lines all).mapM (m := Makes) (test P lines after all) (need { c with slot := 0#usize }
    (taking P lines all ≠ [] ∧ ∀ k ∈ tallies P, k.commit.val + 1 < commit ∨ commit + 1 < k.commit.val))
  (word (tallies P).length, onFirm (fun F => { F with tallies := snoc F.tallies ⟨c.«name».1, vec a.1, word commit,
      (word P.regions.val.length, word a.2.plan.regions.val.length), (word P.nodes.val.length, word a.2.plan.nodes.val.length), ruled 36⟩ })
    { a.2 with slot := c.slot })
/-- The lines of the present attempt that no check covers and that stand after round upto. -/
def uncovered (c : Program) (upto : ℕ) : List ℕ := (Full.uncovered c).filter (standing c.plan · ≤ upto)
/-- A check of a run. An audit has one. -/
def tally (upto after : Usize) : Makes Usize := fun c₀ =>
  let c := settle c₀
  let lines := uncovered c upto.val
  tallied lines after.val (need { c with growth.covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ lines)) }
    (c.plan.run ∧ (IsAudit c.plan → tallies c.plan = [])))

/-! ## The plan -/
/-- Values modulo 2^n ask for a named check ring of at most 22 bits, and stand in open places with no further parts. -/
def widened (c : Program) : Program :=
  let bits := c.wide.getD 0#usize
  if ∀ x ∈ c.plan.nodes.val, ∀ n, x.ring ≠ .Z n ∧ x.ring ≠ .L n then c else need (onFirm ({ · with wide := bits }) c)
    (bits.val ≤ 22 ∧ (∀ x ∈ c.plan.nodes.val, ∀ n, (x.ring = .Z n → n.val ≤ bits.val) ∧ (x.ring = .L n → n = bits)) ∧
      ∀ s ∈ c.plan.steps.val, ∀ n, s.ring = .Z n → s.kind = .Open ∧ s.parts.val = [] ∧
        (c.plan.run → s.packed.isSome ∧ n.val = 17 ∧ bits.val = 17))
def lastRound (P : Plan) : ℕ := max (Full.lastRound P) (lastReveal P)
/-- The rules that grow tests. -/
def tested (c : Program) : Program := need c (c.plan.run ∧ c.plan.ties.val = [] ∧ c.plan.numbers.val = [] ∧
  (∀ x ∈ c.plan.nodes.val.drop c.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧
  (∀ p < c.plan.steps.val.length, Admitted c.plan p) ∧ lastRound c.plan < 256)
/-- The plan of a run so far, or none if a rule is broken, and the program after the call. -/
def grow (c₀ : Program) : Option Plan × Program :=
  let c := tested (widened (place (settle c₀)))
  if c.refused then (none, c) else
  let P := { c.plan with rounds := filed c.plan (lastRound c.plan) }
  (some P, { c with
    plan := P, growth.steps := word P.steps.val.length, growth.nodes := word P.nodes.val.length
    growth.regions := word P.regions.val.length })
def weigh (c : Program) : Program :=
  need { c with plan.weighed := word (max (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
      (most ((formed c).map fun L => Build.readyOf c L.form))) }
    (∀ L ∈ formed c, let d := { c with slot := L.slot.getD 0#usize }; Full.Shaped d L.form ∧ Starred d L.form)
/-- Each own claim with the first holder that knows all its wires, and the rows of the link with their dealers. -/
def owners (P : Plan) : List (Usize × Usize) :=
  ((everyLine P).filter (IsClaim <| line P ·)).map (fun i => (word i, word (((List.range 32).filter (KnowsAll P (line P i))).headD 32))) ++
  (dealers P).zipIdx.flatMap fun d => let i := P.lines.val.length - 2 * (dealers P).length + 2 * d.2
    [(word i, d.1.owner), (word (i + 1), d.1.owner)]
/-- A search takes the program: no place is loose or cut, each own claim has one owner, each vector of ties has one owner or a sum place, and each sum place has one such vector, whose owners send there. -/
def Searched (P : Plan) : Prop := (∀ s ∈ P.steps.val, (∀ v, s.kind ≠ .Loose v) ∧ ∀ k, s.kind ≠ .Cut k) ∧
  (∀ L ∈ P.lines.val, IsClaim L → ∃! j, KnowsAll P L j) ∧ P.factors.val = [] ∧ (∀ L ∈ P.lines.val, L.form.star = none) ∧
  (∀ w < P.own_wires.val, Takes P w) ∧ (∀ i < P.ties.val.length, (∃ a ∈ summed P, a.tie.val = i) ∨ ∃! j, OwnsTie P i j) ∧
  (∀ a ∈ summed P, ∀ j, OwnsTie P a.tie.val j → Sends (step P a.place.val) j) ∧ ((summed P).map (·.place)).Nodup ∧
  (P.steps.val.filter (·.kind = .Sum)).length = (summed P).length
/-- The regions and rounds of a batch. All stands before the reveal, and the streams of pads and covers keep their bounds. -/
def ending (c : Program) : Program :=
  let reveal := lastReveal c.plan
  let P := { c.plan with regions := vec (Build.placed c.plan.regions.val), rounds := filed c.plan reveal }
  need { c with plan := P } ((∀ k ∈ tallies P, k.tests.val.length ≤ 3) ∧ reveal < 256 ∧ (∀ x ∈ P.nodes.val, x.ready.val < reveal) ∧
    (∀ u ∈ P.publics.val, u.ready.val < reveal) ∧ ∀ k < 4, reach P k ≤ streamEnd k)
def closed (c₀ : Program) : Program :=
  let c := opening (widened c₀)
  let d := weigh (if c.plan.ties.val ≠ [] then Full.link c else c)
  ending (tallied (everyLine d.plan) d.plan.weighed.val (onFirm ({ · with owners := vec (owners d.plan) }) (need d (Searched d.plan)))).2
/-- The plan of a batch, or none if a rule is broken. -/
def finish (c : Program) : Option Plan :=
  if c.refused = false ∧ c.plan.run = false ∧ ((∃ i, Full.Tests c.plan .F i) ↔ ∃ j, Full.Deals c.plan j 0) ∧
    ((∃ i, Full.Tests c.plan .P26 i) ↔ ∃ j, Full.Deals c.plan j 1) ∧ Build.ServeOnce c.plan ∧ (closed c).refused = false
  then some (closed c).plan else none

end Refine.SeedEngineFirm.Builder
