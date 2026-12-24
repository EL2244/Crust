import Refine.SeedEngineFirm.Statement.Fields
import Refine.SeedEngineFirm.Statement.Pads
/-! # The vectors of a message of a firm program

The paragraphs on messages, batches and runs in section 3 of specs/exact-robust.md, and on bundles in section 2 of
specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)

deriving instance Inhabited for Last, Test, Summed, Tallied

/-! ## Fields of a firm plan -/
def tallies (P : Plan) : List Tallied := P.firm.elim [] (·.tallies.val)
def summed (P : Plan) : List Summed := P.firm.elim [] (·.summed.val)
def span (P : Plan) : ℕ := P.firm.elim 1 (·.span.val)
def firmBits (P : Plan) : ℕ := P.firm.elim 0 (·.wide.val)
def IsBare (P : Plan) (p : ℕ) : Prop := ∃ F ∈ P.firm, p ∈ nats F.bare.val
def IsAudit (P : Plan) : Prop := ∃ F ∈ P.firm, F.audit = true
/-- The rings of check c, and the check whose commit is sent in round r. -/
def ringsOf (P : Plan) (c : ℕ) : List Ring := (tallies P)[c]!.tests.val.map (·.ring)
def commitIn (P : Plan) (r : ℕ) : Option ℕ := ((List.range (tallies P).length).filter fun c => (tallies P)[c]!.commit.val = r).getLast?
def revealIn (P : Plan) (r : ℕ) : Option ℕ := if r = 0 then none else commitIn P (r - 1)
/-- The bytes of the tails of a message and of its reply. -/
def tails (P : Plan) (r : ℕ) : ℕ × ℕ := match revealIn P r with
  | some c => let e := eachBytes (ringsOf P c) + 32; (e, if IsAudit P then 0 else ((members (preparers P)).card - 1) * e)
  | none => if (commitIn P r).isSome then (64, 64) else (0, 0)

/-! ## Vectors -/
/-- Packed places with their slots and first lanes, or one place: summed, bare, or an input or note. -/
inductive Carry
  | packed (l : List (ℕ × ℕ × ℕ))
  | plain (p : ℕ)
  | bare (p : ℕ)
  | list (p : ℕ)
/-- A vector, with the count of its words or pads, its run of slots, the number of its word and its bytes. -/
structure Load where
  carry : Carry
  ring : Ring
  (senders count : ℕ)
  slots : ℕ × ℕ
  word : Option ℕ
  bytes : ℕ
instance : Inhabited Load := ⟨⟨.list 0, .Bit, 0, 0, (0, 0), none, 0⟩⟩
def Load.Packed (l : Load) : Prop := ∃ s, l.carry = .packed s
def Load.Plain (l : Load) : Prop := ∃ p, l.carry = .plain p
/-- The words for count values, and the units of a value modulo 2^n. -/
def wordCount (m : ℕ) : Ring → ℕ → ℕ
  | .Bit, c | .Z _, c => upto c m
  | .K, c | .L _, c => c * 256 / m
  | .F, c => 11 * c
  | .P26, c => 26 * c
  | _, c => c
def units (n : ℕ) : ℕ := upto n 16
variable (P : Plan) (r : ℕ)
/-- The bundle of a ring on len slots from first on, if it has a lane. -/
def bundleOn (ring : Ring) (first len : ℕ) : Option Load :=
  let all := (places P r).filterMap fun p => ((step P p).packed.filter fun s =>
    (step P p).ring = ring ∧ first ≤ s.val ∧ s.val < first + len).map fun s => (p, s.val)
  let lanes (k s : ℕ) := (((all.take k).filter (·.2 = s)).map fun a => (step P a.1).count.val).sum
  let most := (Finset.range (first + len)).sup (lanes all.length)
  let count := wordCount (deg P) ring most
  if most = 0 then none else some ⟨.packed (all.mapIdx fun k a => (a.1, a.2, lanes k a.2)), ring, preparers P, count, (first, len), none,
    ringBytes ring (if ring = .Bit ∨ ∃ n, ring = .Z n then deg P * count else most)⟩
/-- All bundles, by set of slots and then by ring. In a run each takes the next word. -/
def bundles : List Load :=
  let slots := P.terms.slots.val
  ((List.range (upto slots (span P))).flatMap fun k => ([Ring.Bit, .Residue, .Short] ++ (List.range 64).map zRing).filterMap fun ring =>
    bundleOn P r ring (span P * k) (min (span P) (slots - span P * k))).mapIdx fun i l => { l with word := if P.run then some i else none }
/-- The vector of a place that is not packed, where w is the number of the next word. -/
def single (p w : ℕ) : Load :=
  let s := step P p
  let c := wordCount (deg P) s.ring s.count.val
  let load (carry count word bytes) : Load := ⟨carry, s.ring, s.senders.val, count, (0, 1), word, bytes⟩
  if ∃ j, s.kind = .Input j ∨ s.kind = .Note j then load (.list p) c none (size s)
  else if IsBare P p then load (.bare p) c none (size s)
  else if P.run then load (.plain p) c (some w) (if s.ring = .Bit then (c * deg P + 7) / 8 else size s)
  else load (.plain p) (match s.ring with
    | .Z n => units n.val * s.count.val
    | .L n => units n.val * 256 * s.count.val
    | ring => if classOf ring = 0 then size s else c) none (size s)
/-- The vectors of round r. -/
def loads : List Load := ((places P r).filter fun p => (step P p).packed = none).foldl (init := bundles P r) fun out p =>
  out ++ [single P p (out.filter (·.word.isSome)).length]
/-- The first byte of vector i in the message of j, the first pad of a pair, and the first unit of a cover modulo 2^n. -/
def loadAt (l : List Load) (i j : ℕ) : ℕ := (((l.take i).filter (·.senders.testBit j)).map (·.bytes)).sum
def padAt (l : List Load) (i pair : ℕ) : ℕ :=
  (((l.take i).filter fun a => a.Plain ∧ a.senders &&& pair = pair ∧ classOf a.ring = classOf l[i]!.ring).map (·.count)).sum
def coverAt (m : ℕ) (l : List Load) (i : ℕ) : ℕ := (((l.take i).filter (·.Packed)).map fun a => match a.ring with
  | .Z n => units n.val * m * a.count
  | _ => 0).sum
/-- The points of a bundle from the bytes of one sender. -/
def takeBundle (m : ℕ) (l : Load) (b : Bytes) : Option Vec := match l.ring with
  | .Bit => (unpackBits (m * l.count) b).map fun n => .k ((List.range l.count).map fun i =>
      ∑ c ∈ Finset.range m, bitK (n.testBit (c * l.count + i)) * zeta m ^ c)
  | .Z n => (unpack n.val (m * l.count) b).map fun v => .two n.val ((List.range l.count).map fun i =>
      along (zetaL m n.val) m fun c => v[c * l.count + i]!)
  | ring => decode ring l.count b

/-! ## Readings -/
def carryOf : program.firm.Carry → Carry
  | .Packed l => .packed (l.val.map fun a => (a.1.val, a.2.1.val, a.2.2.val))
  | .Plain p => .plain p.val
  | .Bare p => .bare p.val
  | .List p => .list p.val
def IsLoad (a : program.firm.Load) (l : Load) : Prop := classNo a.ask.class = classOf l.ring ∧ l =
  ⟨carryOf a.carry, a.ring, a.senders.val, a.ask.count.val, (a.ask.slots.1.val, a.ask.slots.2.val), a.word.map (·.val), a.bytes.val⟩
/-- The rules on sets of slots and on tallies that Program keeps. -/
structure Laid : Prop extends Framed P where
  span : 0 < span P ∧ ∀ s ∈ P.steps.val, ∀ k, s.kind ≠ .Cut k
  tallies : (tallies P).length < cap ∧ ∀ c ∈ tallies P, c.tests.val.length ≤ 4 ∧ ∀ t ∈ c.tests.val, CheckRing t.ring

/-- **The calls on vectors and tails.** -/
def Loads : Prop := Words64 → ∀ P, Laid P →
  (∀ c : Usize, c.val < (tallies P).length → program.firm.Plan.rings_of P c ⦃ x => x.val = ringsOf P c.val ⦄) ∧
  (∀ r : Usize, program.firm.Plan.tails P r ⦃ a b => (a.val, b.val) = tails P r.val ⦄) ∧
  ∀ r : Usize, 1 ≤ r.val → r.val ≤ rounds P → program.firm.Plan.loads P r ⦃ x => List.Forall₂ IsLoad x.val (loads P r.val) ⦄ ∧
    ∀ (l : Slice program.firm.Load) (i : Usize), List.Forall₂ IsLoad l.val (loads P r.val) → i.val ≤ l.val.length →
      (∀ j : Usize, j.val < 32 → program.firm.Plan.load_at P l i j ⦃ x => x.val = loadAt (loads P r.val) i.val j.val ⦄) ∧
      program.firm.Plan.cover_at P l i ⦃ x => x.val = coverAt (deg P) (loads P r.val) i.val ⦄ ∧
      (i.val < l.val.length → ∀ pair, program.firm.Plan.pad_at P l i pair ⦃ x => x.val = padAt (loads P r.val) i.val pair.val ⦄)

end Refine.SeedEngineFirm
