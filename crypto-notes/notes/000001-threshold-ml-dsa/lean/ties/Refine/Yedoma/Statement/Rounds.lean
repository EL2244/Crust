import Refine.Yedoma.Statement.Script
import Refine.Yedoma.Statement.Laws
/-! # No reply stops the program, and its steps are those of the model -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Ring)
open Refine.SeedEngine (bit)
open _root_.ExactSeeds (Reply Step RunReq PerSlot Fp)
open Common (Vec Fq q)
variable [X : Engine]

/-! ## What a party is asked to give -/
/-- The ring and the lanes of a wanted vector. -/
def Want.ring : Want → Ring
  | .top .. | .mark .. => .Bit
  | .low .. | .band .. | .release .. => .Residue
  | _ => .Short
def Want.count (s : Script) : Want → ℕ
  | .top _ _ _ n | .low _ _ _ n | .band _ n | .release _ _ _ n => n
  | .shifts _ part _ => (partShape part).places
  | .inner a part r => (s.tries[a]!.facts.heldIn s.p part r).length * 2 ^ (partShape part).inner
  | .outer a part r => (partShape part).rows * (s.tries[a]!.facts.heldIn s.p part r).length
  | .masks a part r => (s.tries[a]!.facts.heldIn s.p part r).length
  | .mark _ part side => (if side = 2 then 1 else 3) * (partShape part).slots
/-- Its numbers lie in range, and what it reads of the script is there. -/
def Want.Fair (s : Script) : Want → Prop
  | .top a r first n => a < s.tries.length ∧ r < s.p.slots ∧ first + n ≤ 4 * (s.p.top r).2
  | .shifts a part r => a < s.tries.length ∧ part < 3 ∧ r < s.p.slots ∧ Ball s.tries[a]!.c
  | .inner a part r | .outer a part r | .masks a part r => a < s.tries.length ∧ part < 3 ∧ r < s.p.slots
  | .mark a part side => a < s.tries.length ∧ part < 3 ∧ side < 3 ∧ Residues 1021 (partShape part).slots s.tries[a]!.parts[part]!.v
  | .low a r first n => s.stage = .low ∧ 0 < s.begun ∧ a = s.current ∧ a < s.tries.length ∧ r < s.p.slots ∧ first + n ≤ 1536 ∧
      Ball s.tries[a]!.c ∧ Residues 16 1536 s.tries[a]!.w1
  | .band first n => 0 < s.begun ∧ ∃ sure doubt, s.count = .band sure doubt ∧ first + n ≤ doubt.length ∧ doubt.length ≤ 1536 ∧
      ∀ i ∈ doubt, i < 1536
  | .release a r first n => s.stage = .release ∧ a = s.current ∧ a < s.tries.length ∧ r < s.p.slots ∧ first + n ≤ 1280 ∧ Ball s.tries[a]!.c

/-! ## The invariant -/
/-- The order of the steps up to the last Mark. -/
def Stage.rank : Stage → ℕ
  | .top => 0 | .fetch k => 3 * k + 1 | .shift k => 3 * k + 2 | .mark k => 3 * k + 3 | _ => 7
/-- The order of the steps on one attempt after it. -/
def Stage.phase : Stage → ℕ
  | .low => 1 | .check k => 2 * (k - 1) | .band => 3 | .release => 5 | _ => 0
namespace Script
variable (s : Script) (n : Net)
/-- w is a vector modulo p, and u a reply, with c lanes that stand after round r. -/
def Short (w : Wire) (c r : ℕ) : Prop := ∃ x ∈ n.node w, x.ring = .Short ∧ x.count = c ∧ x.ready ≤ r
def Stands (u : Public) (ring : Ring) (c r : ℕ) : Prop := ∃ x ∈ n.shown u, x.ring = ring ∧ x.count = c ∧ x.reply ∧ x.ready ≤ r
def Told (u : Public) (ring : Ring) (c : ℕ) : Prop := Stands n u ring c (s.done + 1)
/-- The places x of a part after r of its steps Fetch, Shift and Mark. Its vectors were given by round e, and its replies come by
round d + 1. -/
structure Laid (p : Profile) (y : Facts) (part : ℕ) (x : Places) (r e d : ℕ) : Prop where
  small : x.fetched.length ≤ 32 * (e + 1) ∧ x.early.length ≤ 32 ∧ x.shift.length ≤ 32
  empty : (r = 0 → x.fetch = [] ∧ x.fetched = []) ∧ (r ≤ 1 → x.early = [] ∧ x.shift = [])
  fetch : 1 ≤ r → x.fetch.length = p.slots ∧ ∀ i, ∀ z ∈ x.fetch[i]?, let (k, c) := (partShape part, (y.heldIn p part i).length)
    ∃ a b, Short n a k.places e ∧ Short n b (c * 2 ^ k.inner) e ∧ z = (plain a (2 ^ k.inner), plain b (2 ^ k.inner), ⟨1, k.rows, c, 2 ^ k.inner⟩)
  fetched : r = 1 → ¬ p.flat → x.fetched.length = p.slots ∧
    ∀ i, ∀ w ∈ x.fetched[i]?, Short n w ((partShape part).rows * (y.heldIn p part i).length) (e + 1)
  early : 2 ≤ r → p.flat → x.early.length = p.slots ∧
    ∀ i : ℕ, ∀ v ∈ x.early[i]?, ∀ z ∈ x.fetch[i]?, ∃ j ≤ e + 1, n.early v = some (z.1, z.2.1, z.2.2, j)
  shift : r = 2 → x.shift.length = p.slots ∧ ∀ i, ∀ u ∈ x.shift[i]?, Stands n u .Short (y.heldIn p part i).length (d + 1)
  mark : r = 3 → ∃ u ∈ x.mark, Stands n u .Bit (partShape part).slots (d + 1)
/-- The places of a part of a living attempt, as far as the run has come. -/
def Placed (t : Try) (part : ℕ) : Prop := Laid n s.p t.facts part t.parts[part]! (s.stage.rank - 3 * min part 1) s.done s.done
/-- The pieces are replies modulo q with c lanes in all. -/
def Cut (c : ℕ) : Prop := s.pieces.length ≤ 31 ∧ ∃ l : List ℕ, List.Forall₂ (s.Told n · .Residue) s.pieces l ∧ l.sum = c
/-- The state of a run on the program that shows n. -/
structure Sound : Prop where
  plain : s.Plain ∧ 0 < s.tries.length ∧ 0 < s.gates ∧ s.gates ≤ 16 ∧ s.begun ≤ s.gates ∧ (s.spendGate → 0 < s.begun) ∧
    s.current < s.tries.length ∧ (∀ a ∈ s.spend, a < s.tries.length) ∧ s.spend.length ≤ 16
  net : n.run ∧ n.terms.slots.val = s.p.slots ∧ n.calls ≤ 3500 * (s.stage.rank + 1) + 350 * (6 * s.begun + s.stage.phase) ∧
    n.last ≤ s.done + 1 ∧
    ∀ c ∈ s.check, ∃ v ∈ n.check c, v ≤ s.done + 65
  wants : s.wants.length ≤ n.calls ∧ ∀ w ∈ s.wants, w.2.Fair s ∧ n.node w.1 = some ⟨w.2.ring, w.2.count s, s.done, .given, .free, 0#u32, false⟩
  tries : ∀ t ∈ s.tries, t.parts.length = 3 ∧ Residues 16 1536 t.w1 ∧ t.cTilde.length = 64 ∧ (s.stage ≠ .top → Ball t.c) ∧ (t.alive → ∀ part < 3, s.Placed n t part)
  stage : match s.stage with
    | .top => s.begun = 0 ∧ ∀ t ∈ s.tries, t.alive ∧ let pieces := if s.p.approval ∧ s.p.slots = 1 then s.p.t else s.p.slots
        t.top.length = pieces ∧ ∀ i, ∀ u ∈ t.top[i]?, s.Told n u .Bit (s.piece i pieces 0#u32).2.2.1
    | .fetch k => k ≤ 1 ∧ ¬ s.p.flat ∧ s.begun = 0 ∧ s.living 0 ≠ []
    | .shift k => k ≤ 1 ∧ s.begun = 0 ∧ s.living 0 ≠ []
    | .mark k => k ≤ 1 ∧ s.begun = (if k = 1 ∧ s.single then 1 else 0)
    | .check k => 1 ≤ k ∧ k ≤ 3
    | .low => s.Cut n 1536
    | .band => ∃ sure doubt, s.count = .band sure doubt ∧ s.Cut n doubt.length
    | .release => s.Cut n 1280
  late : s.stage.rank = 7 → 0 < s.begun ∧ s.tries[s.current]!.alive ∧ ∀ sure doubt, s.count = .band sure doubt →
    Residues q 1536 s.v ∧ s.shifts.length = 1536 ∧ sure ≤ 1536 ∧ doubt ≠ [] ∧ doubt.length ≤ 1536 ∧ ∀ i ∈ doubt, i < 1536
  spent : s.stage = .low ∨ (s.stage = .mark 1 ∨ s.stage = .check 1) ∧ ¬ (s.p.flat ∧ s.p.fixed) ∧ (∃ c ∈ s.check, n.check c = some (s.done + 1)) →
    s.spendGate
  quiet : (s.stage.rank < 7 → s.count = .closed) ∧ (s.begun = 0 ↔ s.check = none)
  parties : n.parties = ⟨s.online, 0#u32, s.online, s.online, !s.p.flat⟩
  /-- Under a sealed profile all online parties are guards, and if it is flat and fixed the net records the pieces of Low
  under the word of the program for the next round. On the engine's code this is their round (SealsLow). -/
  seals : n.guards = (if s.p.Sealed then some (s.online, false) else none) ∧ n.sealing = false ∧
    (s.stage = .low → s.p.Sealed ∧ s.p.flat ∧ s.p.fixed → ∀ u ∈ s.pieces, (u, s.done + 1) ∈ n.forced)
/-- The same, against the net m of the last plan, which has the vectors, public vectors, guards and sealed places of the program. The size is at most 2^14 for each call. -/
def Good (E : Sight) (m : Net) : Prop := ∃ n, (∃ z ≤ 2 ^ 14 * n.calls, E.Sees s.program n z) ∧ s.Sound n ∧ m.node = n.node ∧ m.shown = n.shown ∧
  m.terms = n.terms ∧ m.run ∧ m.parties = ⟨s.online, 0#u32, s.online, s.online, !s.p.flat⟩ ∧ (m.guards, m.forced) = (n.guards, n.forced)
end Script

/-- Replies of residues lie under their modulus, as the engine's calls give them. -/
def Reduced (y : Replies) : Prop := ∀ m u, ∀ l ∈ y.residues m u, ∀ x ∈ l, x < m

/-- **No panic.** new returns on 1 to 16 attempts and 1 to 16 gates, and in the first 256 rounds next returns on all replies that stand. What stays fixed in a run stays. -/
def ScriptReturns : Prop := ∀ [Engine] E, Begins E →
  (∀ (p : Profile) t online approvers mu gates (facts : List Facts) limits, p.Valid → p.Fits t → 0 < card online → 0 < gates → gates ≤ 16 →
    facts ≠ [] → facts.length ≤ 16 → (∀ x ∈ facts, x.Fits p) →
    ∃ o ∈ Script.new p t online approvers mu gates facts limits, ∀ a ∈ o.toOption, (∃ m R, E.Plans a.2 m R ∧ a.1.Good E m ∧ m.terms = t) ∧
      a.1.p = p ∧ a.1.online = online ∧ a.1.gates = gates ∧ a.1.done = 0 ∧ a.1.stage = .top ∧ a.1.limits = limits ∧
      a.1.tries.map (·.facts) = facts) ∧
  ∀ (s : Script) m (y : Replies) t, s.Good E m → s.done < 256 → Reduced y → y.Stand m (s.done + 1) → ∃ o s', Script.next y t s = some (o, s') ∧
    s'.p = s.p ∧ s'.online = s.online ∧ s'.gates = s.gates ∧ s'.done = s.done + 1 ∧ s'.limits = s.limits ∧
    s'.tries.map (·.facts) = s.tries.map (·.facts) ∧ (o = .ok (.send none) → s'.Good E m) ∧
    (∀ P, o = .ok (.send (some P)) → ∃ m' R, E.Plans P m' R ∧ s'.Good E m' ∧ m'.terms = m.terms) ∧
    (o = .ok .released → ∃ z ∈ s'.opened y, Residues q 1280 z ∧ s.stage = .release ∧ s'.tries = s.tries ∧ s'.current = s.current)

/-- **Low, Band and Release follow a round in which the run waited for a check**, and the round of its Verdict is answered. This holds in the first 256 rounds. -/
def ScriptWaits : Prop := ∀ [Engine] E, Begins E → ∀ (s : Script) m (y : Replies) t P s', s.Good E m → s.done < 256 → Reduced y →
  y.Stand m (s.done + 1) → Script.next y t s = some (.ok (.send P), s') → s'.stage = .low ∨ s'.stage = .band ∨ s'.stage = .release →
  ((∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single) ∧ ∃ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1

/-! ## The schedule of the model -/
namespace Script
variable (s : Script) (y : Replies)
def short : Bool := s.p.flat ∧ s.single
/-- The next message holds the Verdict of the last check. -/
def Due : Prop := ∃ c ∈ s.check, (Build.verdict c s.program).map (·.1) = some (s.done + 1)
def doubts : List ℕ := match s.count with | .band _ d => d | _ => []
/-- The step of the model that the stage stands for. Fetch and Shift are one step there. -/
def stepOf : Step :=
  let (a, g) := (s.current, s.begun - 1)
  match s.stage with
  | .top => .top
  | .fetch k | .shift k => .shift (k = 1)
  | .mark k => .mark (k = 1)
  | .check 1 => if s.short then .verdict .early a g else if s.Due then .verdict .first a g else .levels a g
  | .check 2 => .verdict .second a g
  | .check _ => .verdict .third a g
  | .low => .low a g
  | .band => .band a g {k | k.val ∈ s.doubts}
  | .release => .release a
/-- The ends of levels and the passes of the last check that lie before the stage. -/
def lead : List Reply := match s.stage with
  | .check 1 => if s.short ∨ ¬ s.Due then [] else [.tick]
  | .low => if s.short then [.pass] else [.tick, .pass]
  | .band | .release => [.pass]
  | _ => []
def number : ExactSeeds.Part → ℕ | .low => 0 | .kept => 1 | .fresh => 2
/-- A value for each slot of the parts that the step on this side has read, and 0 elsewhere. -/
def onSide {α : Type} [Zero α] (side : ℕ) (f : Places → ℕ → α) (a : ℕ) : PerSlot α := fun P j =>
  if (a, number P) ∈ s.living side then f s.tries[a]!.parts[number P]! j else 0
/-- The reply of the model that the reply y to the stage of s stands for, where s' is the state after it. w₁, v and V are those that
readPiece, shifted and opened read from y. A mask above its value is read as one out of range. -/
def heard (s' : Script) : List Reply := match s.stage with
  | .top => [.tops fun a => vector 16 6 s'.tries[a]!.w1]
  | .shift k => [.shifts (s'.onSide k fun x j => (x.v[j]! : ℕ))]
  | .mark k => [.marks (s.onSide k fun x j => (bit ((marksOf y x).toList) j).toNat)]
  | .low => [.low (vector q 6 s'.v)]
  | .band => let m := (s.opened y).getD []
    [.band fun k => if ∀ i < s.doubts.length, m[i]! ≤ s.v[s.doubts[i]!]! then (m[s.doubts.idxOf k.val]! : ℕ) else -1]
  | _ => []
/-- All that a round adds to the view. -/
def said (s' : Script) : List Reply := match s.stage with
  | .check _ => s'.lead.drop s.lead.length
  | _ => s.heard y s' ++ s'.lead
/-- c t₀ for each attempt. -/
def shiftsOf (t : List ℕ) (a : ℕ) : Vec 6 ℤ := hintShifts t s.tries[a]!.c
end Script

/-- The states of a run under the vector t of the key, for these approvers and on what all know of the attempts, with their views. The profile is valid, the
bound on hints is 55, and there is a gate. -/
inductive Viewed (t : List ℕ) (approvers : U32) (facts : List Facts) : Script → List Reply → Prop
  | new {p terms online mu gates limits s P} : Profile.Valid p → limits.hints.val = 55 → 0 < gates →
      Script.new p terms online approvers mu gates facts limits = some (.ok (s, P)) → Viewed t approvers facts s []
  | next {s v y s' P} : Viewed t approvers facts s v → Reduced y → Script.next y t s = some (.ok (.send P), s') →
      Viewed t approvers facts s' (v ++ s.said y s')

/-- **The schedule is the model's.** At each view the stage is the step of the model. The run closes only where the model stops, or
where SampleInBall runs out of bytes. A run that waits for a check takes its pass only once the round of the Verdict is answered. The
parts K are spent with the first step on their side, for the attempts with no mark, and under the laws, in the first 256 rounds, the gate is spent no later than
Protocol.Local.act spends it. Beside the last Mark this holds if the Verdict goes with that message (Due). -/
def ScriptAsModel : Prop := ∀ [Engine] t approvers facts (s : Script) v, Viewed t approvers facts s v → ∀ r : RunReq s.p.model.N,
  r.attempts.length = s.tries.length → r.gates.length = s.gates →
  ExactSeeds.step s.p.model r (s.shiftsOf t) v = s.stepOf ∧
  (∀ E m, Begins E → s.Good E m → s.done < 256 → ∀ a g, s.stepOf = .low a g ∨ s.stepOf = .verdict .first a g ∧ s.p.model.late = false ∨
    s.stepOf = .mark true ∧ s.p.model.late = false ∧ s.Due → s.spendGate) ∧
  ∀ y o s', Reduced y → Script.next y t s = some (o, s') →
    (o = .ok .close → ExactSeeds.step s.p.model r (s'.shiftsOf t) (v ++ s.heard y s') = .stop ∨
      s.stage = .top ∧ ∃ x ∈ s'.tries, ¬ Whole (x.cTilde.take 48)) ∧
    (s.stage = .top → ∀ x ∈ s'.tries, x.cTilde.take 48 = Common.take 48 (Fips204.real.out (s.mu ++ Common.w1Encode (vector 16 6 x.w1))) ∧
      (Whole (x.cTilde.take 48) → chal x.c = Common.sampleInBall (Fips204.real.out (x.cTilde.take 48)))) ∧
    ∀ P, o = .ok (.send P) → (.pass ∈ s.said y s' → (∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single →
        ∀ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1) ∧
      s'.spend = match s.stage, s.heard y s' with
        | .mark 0, [.marks φ] => ExactSeeds.unmarked r [φ]
        | _, _ => []

end Refine.Yedoma.Sign
