import Refine.SeedEngineFirm.Statement.Layout
import Refine.SeedEngineFirm.Statement.Slots
import Refine.SeedEngineFirm.Statement.Words
import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Statement.SafeRun
import Refine.SeedEngine.Statement.Runs
/-! # What a firm plan gives, and the rules that it keeps

Sections 3 to 5 of specs/exact-robust.md, with values modulo 2^n as in section 2 of specs/frazil-robust.md. The vectors of
a message are those of Layout. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open seed_engine.firm.words (Ask)
open Build (word most card)

/-! ## Numbers -/
/-- The notes of the lock by rank, and the owners of own claims and of rows of the link, by line. -/
def locks (P : Plan) : List ℕ := P.firm.elim [] (nats ·.locks.val)
def owned (P : Plan) : List (ℕ × ℕ) := P.firm.elim [] (·.owners.val.map fun a => (a.1.val, a.2.val))
/-- The public bytes after the places of the reply of round r. -/
def appended (P : Plan) (r : ℕ) : ℕ := P.firm.elim 0 fun F => if F.appended.1.val = r then F.appended.2.val else 0
/-- The last round of a tally, or 0. -/
def lastReveal (P : Plan) : ℕ := most ((tallies P).map (·.commit.val + 1))
/-- The bytes of the message of j and of the reply to v in round r. -/
def sentFirm (P : Plan) (r j : ℕ) : ℕ := loadAt (loads P r) (loads P r).length j + (tails P r).1
def repliedFirm (P : Plan) (r v : ℕ) : ℕ := repliedTo P r v + appended P r + (tails P r).2
/-- So many words in the class of a ring, on a run of slots. -/
def askFor (ring : Ring) (count : ℕ) (slots : ℕ × ℕ) : Ask :=
  ⟨[.Bits, .Long, .Short, .Wide].getD (classOf ring) .Large, word count, (word slots.1, word slots.2)⟩
/-- The words of the vectors of round r of a run, and the rings of its commit. Round 0 is Join. -/
def worded (P : Plan) (r : ℕ) : List Ask :=
  if r = 0 then [] else ((loads P r).filter (·.word.isSome)).map fun l => askFor l.ring l.count l.slots
def committed (P : Plan) (r : ℕ) : List Ring := (commitIn P r).elim (if r = 0 then [.K] else []) (ringsOf P)
/-- All words of round r. -/
def asks (P : Plan) (r : ℕ) : List Ask := worded P r ++ (committed P r).map fun ring => askFor ring (wordCount (deg P) ring 1) (0, 1)
/-- A bound on the values that a round reads from one stream of pads or covers of the class c, with pads summed over all places whatever their senders, the most
over all rounds, and their bounds. -/
def reachIn (P : Plan) (r c : ℕ) : ℕ :=
  let l := (loads P r).filter (classOf ·.ring = c)
  max (((l.filter (·.Plain)).map (·.count)).sum * if c = 0 then 8 else 1) <|
    if c = 3 then coverAt (deg P) (loads P r) (loads P r).length else most ((l.filter (·.Packed)).map (·.count * if c = 0 then deg P else 1))
def reach (P : Plan) (c : ℕ) : ℕ := most ((List.range' 1 (rounds P)).map (reachIn P · c))
def streamEnd (c : ℕ) : ℕ := if c = 0 then 2 ^ 26 else 2 ^ 22
/-- The lines under check c. -/
def under (P : Plan) (c : ℕ) : List ℕ := (tallies P)[c]!.tests.val.flatMap Slots.order
/-- The wires that a line reads, but for those of a star: products, dot, linear part, wire and further parts. -/
def readBy (L : Line) : List ℕ := nats ((L.form.products.val.flatMap fun p => [p.1, p.2]) ++
  (L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]) ++ L.form.linear.toList ++ L.wire.toList ++ L.parts.val)
/-- The lines of attempt a that stand after round d, under no check with its commit before d. -/
def audited (P : Plan) (d a : ℕ) : List ℕ := (List.range P.lines.val.length).filter fun i => let L := line P i
  (∀ c < (tallies P).length, (tallies P)[c]!.commit.val < d → i ∉ under P c) ∧ L.«name».val = a ∧
    (∀ w ∈ readBy L, (node P w).ready.val ≤ d) ∧ (L.wire.isSome ∨ ∃ u ∈ L.public, (shown P u.val).ready.val ≤ d)
/-- What lines and checks name exists. -/
structure LinesOk (P : Plan) : Prop where
  checks : ∀ c < (tallies P).length, (under P c).length < cap ∧ ∀ i ∈ under P c, i < P.lines.val.length
  lines : ∀ L ∈ P.lines.val, (readBy L).length < cap ∧ (∀ w ∈ readBy L, w < P.nodes.val.length) ∧
    ∀ u ∈ L.public, u.val < P.publics.val.length

/-! ## Rules -/
/-- The rings of a firm plan whose check ring over 2^n has these bits. -/
def FirmRing (bits : ℕ) (r : Ring) : Prop :=
  PlainRing r ∨ ShortRing r ∨ ∃ n, 1 ≤ n.val ∧ (r = .Z n ∧ n.val ≤ bits ∨ r = .L n ∧ n.val = bits)
/-- The check rings among them. -/
def WholeRing (r : Ring) : Prop := Full.Whole r ∨ ∃ n, r = .L n
/-- A place of a check, whose points the engine hands in. -/
def Handed (P : Plan) (p : ℕ) (kind : Kind) (ring : Ring) (count : ℕ) (senders : U32) (slot : ℕ) : Prop :=
  IsPlace P p kind ring count ∧ (step P p).senders = senders ∧ (step P p).form = none ∧ (step P p).slot.val = slot
/-- The public vector u is given or opened by round r. -/
def Told (P : Plan) (u : Public) (r : ℕ) : Prop := (shown P u.val).ready.val ≤ r ∧
  ((shown P u.val).given = true ∨ ∃ s ∈ P.steps.val, s.kind = .Open ∧ s.public = some u)
/-- The line has a part in slot s. The last row of a dealer has one in slot 0 and wherever bits of numbers lie. -/
def PartIn (P : Plan) (L : Line) (s : ℕ) : Prop := L.slot.elim 0 (·.val) = s ∨ (∃ w ∈ L.parts.val, (node P w.val).slot.val = s) ∨
  L.slot = none ∧ ∃ x ∈ P.numbers.val, ∃ b ∈ x.bits.val, (node P b.1.val).slot.val = s
/-- The gap of the ties of a check ring has a part in slot s. -/
def GapPart (P : Plan) (ring : Ring) (s : ℕ) : Prop := ∃ i, GapIn P ring i ∧ (s = 0 ∨ ∃ w ∈ sides P i, (node P w).slot.val = s)
/-- w is a blind of check c in slot s. -/
def IsBlind (P : Plan) (c : Tallied) (w : Wire) (s : ℕ) : Prop := (node P w.val).slot.val = s ∧ ∃ G i, (node P w.val).op = .Drawn G i ∧
  Among P (if P.run then .RunBlind else .Blind) c.«name».val c.regions.1.val c.regions.2.val G.val
/-- The blinds of a sum lie in the slots in which it has a part, and there are none if it has no part. -/
def BlindsOn (P : Plan) (c : Tallied) (l : List (Option Wire)) (Part : ℕ → Prop) : Prop := (l = [] ↔ ∀ s, ¬ Part s) ∧
  ∀ s (h : s < l.length), (l[s].isSome ↔ Part s) ∧ ∀ w ∈ l[s], IsBlind P c w s
/-- One ring of check c. What its rows read stands before its weights, its levels and places of Open come before the commit, and
its masks, blinds and kept wires are wires of the check. -/
structure TestIn (P : Plan) (c : Tallied) (t : Test) : Prop where
  rules : Slots.TestOk fieldK P t ∨ Slots.TestOk fieldF P t ∨ Slots.TestOk fieldP P t ∨
    1 ≤ firmBits P ∧ Slots.TestOk (fieldL (deg P) (firmBits P)) P t
  weighed : t.weighed.val + t.blocks.val.length < c.commit.val ∧ (P.run = false → t.weighed = P.weighed)
  order : (Slots.order t).Nodup ∧ (t.blocks.val ≠ [] → Slots.order t ≠ [])
  rows : ∀ i ∈ Slots.order t, (P.run → (line P i).«name» = c.«name») ∧ (∀ w ∈ rowWires (line P i), (node P w).ready.val ≤ t.weighed.val) ∧
    ∀ u ∈ (line P i).public, Told P u t.weighed.val
  levels : ∀ l < t.blocks.val.length, Handed P (nats t.levels.val)[l]! .Kept t.ring (2 * Slots.blocks t l - 2) P.parties.preparers 0 ∧
    (step P (nats t.levels.val)[l]!).round.val = t.weighed.val + 1 + l
  lasts : ∀ a ∈ t.lasts.val, let r := (step P a.place.val).round.val
    Handed P a.place.val .Open t.ring 1 P.parties.narrow a.slot.val ∧ t.weighed.val + t.blocks.val.length < r ∧ r < c.commit.val ∧
    (node P a.mask.val).slot = a.slot ∧ DrawnFrom P a.mask.val (if P.run then .RunMask else .Mask) ∧
    (∀ s ∈ P.steps.val, a.mask ∉ s.mask.toList ++ s.also.val.map (·.1)) ∧ IsBlind P c a.blind a.slot.val
  blinds : BlindsOn P c t.rows.val (fun s => ∃ i ∈ Slots.order t, PartIn P (line P i) s ∨ s = 0 ∧ t.blocks.val ≠ []) ∧
    BlindsOn P c t.gap.val (GapPart P t.ring) ∧ (Slots.order t ≠ [] ∨ t.gap.val ≠ [])
  flat : t.blocks.val = [] → P.parties.folds → ∀ i ∈ Slots.order t, ¬ Slots.Multiplies (line P i)
  inside : ∀ w ∈ ((nats t.levels.val).flatMap fun p => (step P p).mask.toList ++ (step P p).out.toList) ++
    (t.lasts.val.flatMap fun a => [a.mask, a.blind]) ++ (t.rows.val ++ t.gap.val).filterMap id, c.wires.1.val ≤ w.val ∧ w.val < c.wires.2.val
/-- A check ends by the last round, has one test for each of its rings, and no original of a copy among its regions lies before them. -/
structure TallyOk (P : Plan) (c : Tallied) : Prop where
  rounds : 1 ≤ c.commit.val ∧ c.commit.val < rounds P
  rings : c.tests.val ≠ [] ∧ (c.tests.val.map (·.ring)).Sublist [.K, .F, .P26, .L (word (firmBits P))]
  ranges : c.regions.1.val ≤ c.regions.2.val ∧ c.regions.2.val ≤ P.regions.val.length ∧ c.wires.2.val ≤ P.nodes.val.length ∧
    ∀ r, c.regions.1.val ≤ r → r < c.regions.2.val → ∀ k ∈ (region P r).copy, c.regions.1.val ≤ k.val
  tests : ∀ t ∈ c.tests.val, TestIn P c t
/-- Party j has numbers in the vector of ties i. -/
def OwnsTie (P : Plan) (i j : ℕ) : Prop := ∃ x ∈ P.numbers.val, x.owner.val = j ∧ ∃ k a, x.factors = .Direct k a ∧ k.val = i
/-- The side of the ties is given once the sum place has its reply, and μ is a source. Both lie in slot 0. -/
def SummedOk (P : Plan) (a : Summed) : Prop := let k := (step P a.place.val).count.val
  a.tie.val < P.ties.val.length ∧ IsPlace P a.place.val .Sum .Residue k ∧ (∀ j, OwnsTie P a.tie.val j → Sends (step P a.place.val) j) ∧
  IsWire P a.mu.val .Residue k ∧ DrawnFrom P a.mu.val .Source ∧ (node P a.mu.val).slot.val = 0 ∧
  ∃ w, sides P a.tie.val = [w] ∧ IsWire P w .Residue k ∧ (node P w).op = .Given ∧ (node P w).slot.val = 0 ∧
    (step P a.place.val).round.val ≤ (node P w).ready.val
/-- A search takes wire w of the caller: no whole or known value is given, only drawn values are read modulo 2, and values modulo 2^n lie under a
check ring of 22 bits, where given ones have 22 bits. -/
def Takes (P : Plan) (w : ℕ) : Prop := let x := node P w
  (x.op = .Given → ¬ WholeRing x.ring ∧ x.known.val = 0) ∧ (∀ a, x.op = .Low a → ∃ G i, (node P a.val).op = .Drawn G i) ∧
  ∀ n, x.ring = .Z n → firmBits P = 22 ∧ (x.op = .Given → n.val = 22)
/-- The rules of section 5. -/
structure Searchable (P : Plan) : Prop where
  plain : P.factors.val = [] ∧ (∀ L ∈ P.lines.val, L.form.star = none) ∧ ∀ w < P.own_wires.val, Takes P w
  ties : ∀ i < P.ties.val.length, sides P i ≠ [] ∧ ((∃ a ∈ summed P, a.tie.val = i) ∨ ∃! j, OwnsTie P i j)
  sums : ((summed P).map (·.tie)).Nodup ∧ ((summed P).map (·.place)).Nodup ∧ (∀ a ∈ summed P, SummedOk P a) ∧
    ∀ p < P.steps.val.length, (step P p).kind = .Sum → ∃ a ∈ summed P, a.place.val = p
  reach : ∀ c < 4, reach P c ≤ streamEnd c
/-- A line on bits with no place, and the holders that know all its wires. -/
def IsClaim (L : Line) : Prop := L.ring = .Bit ∧ L.wire = none ∧ L.public = none
def KnowsAll (P : Plan) (L : Line) (j : ℕ) : Prop := j < P.terms.n.val ∧ ∀ w ∈ formWires L.form, Knows P w j
/-- A firm batch. -/
structure BatchOk (P : Plan) : Prop where
  draw : Sourced P ∧ DrawOk P
  flow : FlowOk P
  link : if P.link.isSome then LinkOk P ∧ P.ties.val ≠ [] else P.ties.val = [] ∧ P.numbers.val = []
  dealers : ((dealers P).map (·.owner)).Nodup ∧ (∀ x ∈ P.numbers.val, ∃ d ∈ dealers P, d.owner = x.owner) ∧
    ∀ d ∈ dealers P, ∀ l, l ∈ nats d.numbers.val ↔ l < P.numbers.val.length ∧ (numbersAt P l).owner = d.owner
  tally : ∃ c, tallies P = [c] ∧ c.«name».val = 0 ∧ c.tests.val.length ≤ 3 ∧ c.commit.val + 1 = rounds P ∧
    (∀ s ∈ P.steps.val, s.round.val < c.commit.val) ∧ P.own_wires.val ≤ c.wires.1.val
  ready : (∀ x ∈ P.nodes.val, x.ready.val < rounds P) ∧ ∀ u ∈ P.publics.val, u.ready.val < rounds P
  locks : List.Forall₂ (fun p j => IsPlace P p (.Note (word j)) .Bit 512 ∧ (step P p).round.val = 1) (locks P) (listed (preparers P)) ∧
    ∀ p < P.steps.val.length, ∀ j, (step P p).kind = .Note j → (step P p).ring = .Bit → p ∈ locks P
  alone : ¬ IsAudit P ∧ (∀ p, ¬ IsBare P p) ∧ (∀ r, appended P r = 0) ∧ (firmBits P = 0 ∨ firmBits P = 22)
  narrow : listed P.parties.narrow.val = (listed (preparers P)).take (P.terms.f.val + 1)
  packed : ∀ s ∈ P.steps.val, ∀ k ∈ s.packed, 1 < span P ∧ k.val < span P
  owners : ∃ l, owned P = l ++ (Batch.dealers P).zipIdx.flatMap (fun d => let i := P.lines.val.length - 2 * (Batch.dealers P).length + 2 * d.2
      [(i, d.1.owner.val), (i + 1, d.1.owner.val)]) ∧
    l.map (·.1) = (List.range P.lines.val.length).filter (IsClaim <| line P ·) ∧ ∀ a ∈ l, ∀ j, KnowsAll P (line P a.1) j ↔ j = a.2
  search : Searchable P
/-- The rule on the places of a firm run. Products stand in dots and stars alone, and whole values in places of checks alone. -/
def Admitted (P : Plan) (p : ℕ) : Prop := let s := step P p
  (s.kind = .Kept ∨ s.kind = .Open) ∧ s.also.val = [] ∧ (∀ f ∈ s.form, f.products.val = [] ∧ ¬ WholeRing s.ring) ∧
  if IsBare P p then 2 < s.round.val ∧ (commitIn P (s.round.val - 2)).isSome ∧
      ∀ t ∈ P.steps.val, t.kind = .Kept → s.round.val ≤ t.round.val ∨ t.round.val + 2 < s.round.val
    else s.senders = P.parties.preparers ∧ (s.packed.isSome → s.kind = .Open → s.form.isSome ∧ s.dot = none ∧ s.round.val = 1)
/-- A firm run or audit. Values modulo 2^n stand in packed places alone, with n and the check ring at 17. A region ends with its last wire,
so no later plan adds one. Stays reads the list of checks, which is empty here, so a line of whole values may read the kept wire of a level. By RunRules no line of a built plan does. -/
structure OnlineOk (P : Plan) : Prop where
  unlinked : P.link = none ∧ P.ties.val = [] ∧ P.numbers.val = [] ∧ summed P = [] ∧ locks P = [] ∧ P.parties.narrow = P.parties.preparers
  wires : ∀ x ∈ P.nodes.val, x.ready.val < cap ∧ (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0)
  places : ∀ p < P.steps.val.length, Admitted P p ∧ ∀ n, (step P p).ring = .Z n → (step P p).packed.isSome ∧ n.val = 17 ∧ firmBits P = 17
  bare : ∀ p, IsBare P p → p < P.steps.val.length ∧ let s := step P p
    s.kind = .Open ∧ s.ring = .Residue ∧ s.packed = none ∧ s.dot = none ∧ s.parts.val = [] ∧ P.terms.f.val < card s.senders ∧
      ∃ w, s.form = some (Full.lone (some w))
  regions : ∀ G ∈ P.regions.val, G.family = .All ∧ (G.stream = .RunBlind ∨ G.stream = .RunMask ∧ G.copy = none)
  filled : ∀ r < P.regions.val.length, ∃ w < P.nodes.val.length, ∃ G a, (node P w).op = .Drawn G a ∧ G.val = r ∧
    a.val + pieces (node P w) = (region P r).len.val
  shown : ∀ w < P.nodes.val.length, (node P w).op = .Shown → ∃ s ∈ P.steps.val, s.out.map (·.val) = some w
  masks : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask, IsMask P a.val ∧ ∀ p' < P.steps.val.length, (step P p').mask = some a → p' = p
  forms : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Stays P w
  lines : ∀ L ∈ P.lines.val, (L.wire.isSome ∨ L.public.isSome) ∧ L.form.products.val = [] ∧ ∀ w ∈ rowWires L, Stays P w
  sizes : (P.steps.val.map fun s => wordCount (deg P) s.ring s.count.val + 8).sum < 2 ^ 31 ∧ ∀ r, appended P r < cap
  audit : IsAudit P → (tallies P).length ≤ 1
  early : ∀ s ∈ P.steps.val, ∀ e ∈ s.inner, e.outer.val = 1 ∧ ∃ L a, s.dot = some (Full.outerDot L e a) ∧ s.form = some (Full.lone (some a))
  rowed : ∀ s ∈ P.steps.val, (s.form = none → WholeRing s.ring) ∧ (s.inner.isSome → s.packed = none)
/-- **The rules on firm plans** that the calls of parties, the coordinator, accounts and searches need. Accounts also take Rowed, which runs keep, searches a bound of 2^56 on all lanes, and claims on honest parties further rules (BuiltRules). -/
structure FirmOk (P : Plan) : Prop extends Framed P where
  laid : Laid P
  shown : ∀ u ∈ P.publics.val, PlainRing u.ring ∨ ShortRing u.ring ∨ ∃ n, u.ring = .Z n ∨ u.ring = .L n
  small : ∀ L ∈ P.lines.val, ∀ n, L.ring ≠ .L n
  formed : ∀ L ∈ P.lines.val, (L.dot = none → formWires L.form ≠ []) ∧ (Full.Whole L.ring → L.slot.elim 0 (·.val) = 0) ∧
    (L.parts.val ≠ [] → LaneRing L.ring)
  fresh : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, (Batch.shown P u.val).given = false ∧
    ∀ p' < P.steps.val.length, (step P p').public = some u → p' = p
  ends : ∀ G ∈ P.regions.val, G.start.val + blocksOf G.unit G.len.val ≤ 2 ^ 50
  kind : P.firm.isSome ∧ P.seals = none ∧ P.covered = false ∧ P.folds.val = [] ∧ P.checks.val = [] ∧ Batch.rounds P < 256
  senders : P.terms.n.val = 3 * P.terms.f.val + 1 ∧ P.terms.slots.val = P.terms.f.val + 1 ∧ P.parties.outsiders.val = 0 ∧
    P.parties.wide = P.parties.preparers ∧ span P + 2 * P.terms.f.val = card P.parties.preparers ∧
    (P.parties.folds = true ↔ card P.parties.preparers ≤ 3 * P.terms.f.val)
  rings : firmBits P ≤ 22 ∧ ∀ x ∈ P.nodes.val, FirmRing (firmBits P) x.ring
  draw : Drawable P ∧ ∀ G ∈ P.regions.val, G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short ∨ ∃ b, G.unit = .Number b
  places : ∀ s ∈ P.steps.val, FirmRing (firmBits P) s.ring ∧ s.unseen.val = 0 ∧ (∀ v, s.kind ≠ .Loose v) ∧ (∀ n, s.ring = .Z n → s.kind = .Open ∧ s.parts.val = []) ∧
    (∀ a ∈ s.mask, ∀ o ∈ s.out, a.val < o.val) ∧ ∀ a ∈ s.also.val, a.1.val < a.2.val
  lines : ∀ L ∈ P.lines.val, Slots.LineOk P L ∧ FirmRing (firmBits P) L.ring ∧ (L.slot = none → L.ring = .K) ∧
    (L.wire = none ∨ L.public = none) ∧ ∀ n, L.ring = .Z n → L.wire = none ∧ L.parts.val = []
  size : (P.lines.val.map fun L => L.dot.elim 0 fun d => max d.rows.val d.cols.val * d.inner.val * d.outer.val).sum < cap ∧
    (P.nodes.val.map (·.count.val + 1)).sum < 2 ^ 62 ∧ P.publics.val.length < 2 ^ 31 ∧ LinesOk P
  tallies : (tallies P).Pairwise (fun a b => a.commit.val + 1 < b.commit.val ∨ b.commit.val + 1 < a.commit.val) ∧
    ∀ c ∈ tallies P, TallyOk P c
  mode : if P.run then OnlineOk P else BatchOk P

/-! ## Claims -/
/-- **The calls that read a field** return on all plans. -/
def Reads : Prop := ∀ P : Plan,
  program.firm.Plan.is_firm P ⦃ b => b = P.firm.isSome ⦄ ∧ program.firm.Plan.is_audit P ⦃ b => (b = true ↔ IsAudit P) ⦄ ∧
  program.firm.Plan.tallies P ⦃ l => l.val = tallies P ⦄ ∧ program.firm.Plan.locks P ⦃ l => nats l.val = locks P ⦄ ∧
  program.firm.Plan.firm_bits P ⦃ x => x.val = firmBits P ⦄ ∧ ∀ i : Usize,
    program.firm.Plan.is_bare P i ⦃ b => (b = true ↔ IsBare P i.val) ⦄ ∧ program.firm.Plan.appended P i ⦃ x => x.val = appended P i.val ⦄ ∧
    program.firm.Plan.commit_in P i ⦃ c => c.map (·.val) = commitIn P i.val ⦄ ∧
    program.firm.Plan.reveal_in P i ⦃ c => c.map (·.val) = revealIn P i.val ⦄ ∧
    (i.val < (tallies P).length → audit.Plan.commit P i ⦃ x => x = (tallies P)[i.val]!.commit ⦄) ∧
    (i.val < P.lines.val.length → audit.Plan.starred P i ⦃ b => b = (line P i.val).form.star.isSome ⦄)
/-- **Words, bounds and the bytes of a message.** -/
def Counts : Prop := Words64 → ∀ P, Laid P →
  program.firm.Plan.reach P ⦃ x => nats x.val = (List.range 4).map (reach P) ⦄ ∧ ∀ r : Usize, r.val ≤ rounds P →
    program.firm.Plan.asks P r ⦃ l first => l.val = asks P r.val ∧ first.val = (worded P r.val).length ⦄ ∧
    (1 ≤ r.val → ∀ j : Usize, j.val < 32 → program.firm.Plan.sent_firm P r j ⦃ x => x.val = sentFirm P r.val j.val ⦄)
/-- **The lines of checks and audits.** -/
def Listed : Prop := Words64 → ∀ P, LinesOk P →
  (∀ c : Usize, c.val < (tallies P).length → audit.Plan.under P c ⦃ l => nats l.val = under P c.val ⦄) ∧
  (∀ (i : Usize) (out : alloc.vec.Vec Wire), i.val < P.lines.val.length → out.val.length < 2 ^ 62 →
    audit.Plan.reads P i out ⦃ l => nats l.val = nats out.val ++ readBy (line P i.val) ⦄) ∧
  ∀ d a : Usize, d.val < cap → audit.Plan.audited P d a ⦃ l => nats l.val = audited P d.val a.val ⦄
/-- **On a firm plan,** the sizes of messages and replies and the held bits. Its words keep the rules on words. -/
def OnFirm : Prop := Words64 → ∀ P, FirmOk P →
  (∀ r j : Usize, 1 ≤ r.val → r.val ≤ rounds P → j.val < 32 →
    Plan.sent P r j ⦃ x => x.val = sentFirm P r.val j.val ⦄ ∧ Plan.replied P r j ⦃ x => x.val = repliedFirm P r.val j.val ⦄) ∧
  (∀ n, Plan.held P n ⦃ x => x.val = held P n.val ⦄) ∧ ∀ r ≤ rounds P, AsksOk P.terms (preparers P) (asks P r)

end Refine.SeedEngineFirm
