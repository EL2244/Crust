import Refine.GlazeLevers.Statement.Steps
/-! # The calls of a session (section 4 of specs/glaze-lasting-levers.md) -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort)
open Common (Bytes)
open Glaze (Runs Words64)
open MoulinUnaided.Wire (Holding Came Parties)
open MoulinUnaided.Ring (big)
open GlazeLasting (IsZ AreZ Alike PairsIs DrawsIs outcome)
open GlazeLasting.Check (timesX)
open GlazeSamples (Loaded Macs IsLoaded IsWrite hashed modQ onQ)

/-- The lengths and sizes that each stage keeps. From Multiply on, both verdicts of the early test are clear. -/
structure Sess.Fine (σ : Sess) : Prop where
  (plan : σ.plan.Fits) (size : 2 ≤ σ.size ∧ σ.size ≤ 32) (vectors : σ.a.length = σ.plan.samples)
  (lasting : σ.weights.length = σ.size ∧ σ.keyed.length = σ.plan.n ∧ σ.slots.length = σ.plan.n ∧ σ.pads.length = σ.size * σ.plan.pads)
  (held : σ.held.length + 1 = σ.size ∧ ∀ v ∈ σ.held, v.length = σ.plan.rows + σ.plan.handed)
  (tags : σ.tags.length + 1 = σ.size ∧ ∀ m ∈ σ.tags, m.joined.length = σ.plan.rows + σ.plan.handed ∧ (σ.stage ≤ 4 → m.columns.isSome))
  (keys : if σ.stage ≤ 1 then σ.keys = [] ∧ σ.ct = [] else σ.keys.length + 1 = σ.size ∧
    (∀ m ∈ σ.keys, m.joined.length = σ.plan.rows + σ.plan.handed ∧ (σ.stage ≤ 5 → m.columns.isSome)) ∧ σ.rest.length = σ.plan.n)
  (phase : σ.stage ≤ 6 → σ.phase.length = σ.plan.n ∧ (∀ x ∈ σ.phase, |x| < if σ.stage ≤ 1 then 2 ^ 60 - 2 ^ 20 else 2 ^ 60) ∧ (2 ≤ σ.stage → σ.ct.length = σ.plan.n))
  (z : if σ.stage ≤ 2 then σ.z = [] ∧ σ.y.length = σ.plan.rows ∧ ∀ x ∈ σ.y, |x| < 2 ^ 80 else σ.z.length = σ.plan.rows ∧ (σ.stage = 3 → ∀ x ∈ σ.z, |x| ≤ 2 ^ 76))
  (early : ∀ w ∈ σ.early, w.chi.map List.length = .replicate 3 σ.plan.rows ∧ w.back.map List.length = .replicate 3 σ.plan.n ∧
    w.lasting.map List.length = .replicate 3 8192 ∧ w.beta.length = 3 ∧ w.lanes.map List.length = .replicate 2 (σ.plan.rows + σ.plan.handed))
  (verdict : σ.stage ≤ 5 → σ.failed = false) (products : 7 ≤ σ.stage → σ.products.length = 256 * σ.plan.products.length)
  (cleared : 7 ≤ σ.stage → σ.failed = false ∧ σ.off = false)
def Rows (v : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (x : List (List GlazeLasting.ZQ)) : Prop := List.Forall₂ (AreZ ·.val ·) v.val x
/-- The code holds beta as its products with 1, X and X^2. -/
def EarlyIs (e : session.Early) (w : Early) : Prop :=
  Rows e.chi w.chi ∧ Rows e.back w.back ∧ Rows e.lasting w.lasting ∧ Rows e.beta ((List.range 3).map (timesX^[·] w.beta)) ∧ Rows e.lanes w.lanes
def MacsIs (n : ℕ) (m : session.Macs) (x : Macs) : Prop := Option.Rel (GlazeSamples.Tags.IsTable IsZ · n) m.columns x.columns ∧ AreZ m.joined.val x.joined
structure SessionIs (s : session.Session) (σ : Sess) : Prop where
  (pairs : PairsIs s.pairs σ.pairs) (plan : planOf s.plan = σ.plan) (names : bytes s.sid.val = σ.sid ∧ bytes s.weighed.val = σ.weighed)
  (numbers : s.load.id = σ.load ∧ s.stage.val = σ.stage ∧ s.spent.val = σ.spent)
  (draws : Option.Rel DrawsIs s.draws σ.draws) (vectors : Ring.IsVectors s.vectors 32 σ.a)
  (residues : AreZ s.weights.val σ.weights ∧ AreZ s.keyed.val σ.keyed ∧ AreZ s.rest.val σ.rest ∧ AreZ s.ct.val σ.ct ∧ AreZ s.pads.val σ.pads)
  (integers : s.phase.val.map (·.val) = σ.phase ∧ s.y.val.map big = σ.y ∧ s.z.val.map (·.val) = σ.z)
  (slots : Holding s.slots.val σ.slots ∧ Holding s.products.val σ.products)
  (matrix : Option.Rel (Matrix.Is · σ.plan.cls σ.plan.n) s.matrix σ.matrix) (early : Option.Rel EarlyIs s.early σ.early)
  (held : List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) s.held.val σ.held)
  (macs : List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) s.tags.val σ.tags ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) s.keys.val σ.keys)
  (verdict : (s.verdict.val[0]!.val = 0 ↔ σ.off = false) ∧ (s.verdict.val[1]!.val = 0 ↔ σ.failed = false))
  fine : σ.Fine
/-- The load that bears the session's name is that of its party. -/
def Sess.On (σ : Sess) (l : Loaded) : Prop := l.load = σ.load → l.store.party = σ.pairs.party
/-- The step keeps members, plan, load, and spent groups, and goes to this stage. Only the reply to Upload moves the slots, and Carried.Stays says which. -/
def Sess.Then (σ : Sess) (stage : ℕ) (σ' : Sess) : Prop :=
  σ'.pairs = σ.pairs ∧ σ'.plan = σ.plan ∧ σ'.load = σ.load ∧ σ'.spent = σ.spent ∧ (stage ≠ 2 → σ'.slots = σ.slots) ∧ σ'.stage = stage
/-- Both give the same value and state, or the same refusal, which ends the session and keeps its plan. -/
def Goes {α β : Type} (σ : Sess) (stage : ℕ) (R : α → β → Prop) (r : core.result.Result α error.Abort) (s : session.Session)
    (y : Except error.Abort (β × Sess)) : Prop :=
  Alike (fun a b => R a b.1 ∧ SessionIs s b.2 ∧ σ.Then stage b.2) r y ∧ ∀ e, y = .error e → s.stage.val = 255 ∧ planOf s.plan = σ.plan
/-- What is sent, with the lengths of the fields of the step. -/
def Sends (σ : Sess) (m : Move) (d : alloc.vec.Vec (alloc.vec.Vec U8)) (x : List Bytes) : Prop := owned d.val = x ∧
  ∀ ps : Parties, ps.signers.length = σ.size → x.map List.length = (σ.plan.fields m).map fun f => MoulinUnaided.Wire.len (f.sent ps σ.pairs.place)
def MessagesAre (v : List (alloc.vec.Vec glaze_lasting.zq.Zq × alloc.vec.Vec U8 × alloc.vec.Vec U8)) (m : List (List GlazeLasting.ZQ × Bytes × Bytes)) : Prop :=
  List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.1.val = b.2.1 ∧ bytes a.2.2.val = b.2.2) v m

namespace Session
/-- **The small calls**, which pool, coordinator and Check use. -/
class Base [Ext] : Prop where
  context : ∀ (dg : Std.Array U8 64#usize) (x : Slice U8), x.length < 2 ^ 32 → session.upload_context dg x ⦃ r => bytes r.val = GlazeSamples.Session.context (bytes dg.val) (bytes x.val) ⦄
  hashed : ∀ (cx : Std.Array U8 64#usize) (p v : Usize) (m : Slice U8) (x : Slice glaze_lasting.zq.Zq) {y}, AreZ x.val y → m.length < 2 ^ 32 → y.length < 2 ^ 20 →
    session.hashed cx (Array.make 2#usize [p, v]) m x ⦃ r => bytes r.val = hashed (bytes cx.val) p.val v.val (bytes m.val) y ⦄
  others : ∀ {s σ}, SessionIs s σ → s.others ⦃ v => nats v.val = σ.others ⦄
  partners : ∀ {s σ}, SessionIs s σ → s.partners ⦃ v => nats v.val = σ.partners ⦄
  ready : ∀ {s σ}, SessionIs s σ → s.ready ⦃ b => b = true ↔ σ.stage = 8 ⦄
  admitted : ∀ {s σ L l}, SessionIs s σ → IsLoaded L l → s.admitted L ⦃ r => outcome id r = σ.admitted l ⦄
  passed : ∀ {s σ L l} (x : U64) (b : Bool), SessionIs s σ → IsLoaded L l → (x.val = 0 ↔ b = false) → s.passed L x ⦃ r => outcome id r = σ.passed l b ⦄
  toward : ∀ {s σ} (j g : Usize), SessionIs s σ → j.val < σ.size → g.val < σ.plan.groups → s.toward j g ⦃ v => AreZ v.val (σ.toward j.val g.val) ⦄
  erase : ∀ {s σ} (g : ℕ) (a b : Usize), SessionIs s σ → 2 ≤ σ.stage → g < σ.plan.groups → a.val = σ.plan.first g → b.val = σ.plan.first (g + 1) →
    s.erase a b ⦃ r => SessionIs r (σ.erase a.val b.val (6 + 10 * g) (16 + 10 * g)) ⦄
  read : ∀ {s σ} (step : U8) (cx : Std.Array U8 64#usize) (x : Slice U8) (count : Usize), SessionIs s σ → count.val ≤ 5 →
    s.read step cx x count ⦃ r => Alike (MessagesAre ·.val) r (σ.read step.val (bytes cx.val) (bytes x.val) count.val) ⦄
  slots : ∀ {s σ}, SessionIs s σ → session.Session.impl.slots s ⦃ v => Holding v.val σ.slots ⦄
  products : ∀ {s σ}, SessionIs s σ → session.Session.impl.products s ⦃ v => Holding v.val σ.products ⦄
  eraseProducts : ∀ {s σ}, SessionIs s σ → s.erase_products ⦃ r => SessionIs r σ.eraseProducts ⦄
  constants : ∀ {s σ}, SessionIs s σ → s.constants ⦃ c => big c.lane_bound = 2 ^ 111 ⦄

/-- **The steps**, in turn or not, on all replies that passed the channel's test of form and on all bytes beside them, with frames below 2^32 bytes. On an ended session each step
refuses and changes nothing, Project once its matrix is drawn. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  upload : ∀ {L l a π} (p : session.Plan) (sid dg : Std.Array U8 64#usize) {d key}, IsLoaded L l → PairsIs a π → DrawsIs d key →
    p.samples.val < 2 ^ 32 → p.products.length < 2 ^ 32 →
    Runs (session.Session.upload L a p sid dg d) (O.upload l π (planOf p) (bytes sid.val) (bytes dg.val) key).run fun r y =>
      Alike (fun x y => SessionIs x.1 y.2 ∧ (bytes x.2.1.val, bytes x.2.2.1.val, bytes x.2.2.2.val) = y.1 ∧ y.1.1.length = (148 * y.2.plan.rows + 7) / 8 ∧
        y.1.2.1.length = y.2.plan.sentSamples ∧ y.1.2.2.length < 2 ^ 22 ∧ y.2.pairs = π ∧ y.2.plan = planOf p ∧ y.2.load = l.load ∧ y.2.stage = 1 ∧ y.2.spent = 0 ∧ l.store.party = π.party) r y
  uploaded : ∀ {s σ L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize) (u q b : Slice U8), SessionIs s σ → IsLoaded L l → σ.On l →
    Came Y y σ.size i.val (σ.plan.fields .listed) → b.length < 2 ^ 32 →
    Runs (s.uploaded L dg Y i u q b) (O.uploaded σ l (bytes dg.val) y i.val (bytes u.val) (bytes q.val) (bytes b.val)).run fun r => Goes σ 2 (fun _ _ => True) r.1 r.2
  project : ∀ {s σ} t, SessionIs s σ → Runs (s.project t) (O.project σ (bytes t.val)).run fun r => Goes σ 3 (Sends σ .project) r.1 r.2
  projected : ∀ {s σ Y y} (i : Usize), SessionIs s σ → Came Y y σ.size i.val (σ.plan.fields .project) →
    Runs (s.projected Y i) (O.projected σ y i.val).run fun r => Goes σ 4 (fun _ _ => True) r.1 r.2
  early : ∀ {s σ L l} t (dg : Std.Array U8 64#usize), SessionIs s σ → IsLoaded L l → σ.On l →
    Runs (session.Session.impl.early s L t dg) (O.early σ l (bytes t.val) (bytes dg.val)).run fun r => Goes σ 5 (Sends σ .early) r.1 r.2
  testEarly : ∀ {s σ L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize), SessionIs s σ → IsLoaded L l → σ.On l →
    Came Y y σ.size i.val (σ.plan.fields .early) →
    Runs (s.test_early L dg Y i) (O.testEarly σ l (bytes dg.val) y i.val).run fun r y =>
      Goes σ 6 (fun w x => IsWrite w x.1 ∧ IsLoaded r.2.2 x.2 ∧ ∃ failed, x = l.mark σ.partners failed) r.1 r.2.1 y ∧ ∀ e, y = .error e → r.2.2 = L
  multiply : ∀ {s σ L l}, SessionIs s σ → IsLoaded L l →
    Runs (s.multiply L) (O.multiply σ l).run fun r => Goes σ 7 (fun v x => bytes v.val = x ∧ x.length = σ.plan.sentBits σ.size) r.1 r.2
  multiplied : ∀ {s σ} (x : Slice U8), SessionIs s σ → Runs (s.multiplied x) (O.multiplied σ (bytes x.val)).run fun r => Goes σ 8 (fun _ _ => True) r.1 r.2
  ended : ∀ (s : session.Session) L dg Y i u q b t, s.stage.val = 255 → (planOf s.plan).Fits →
    s.uploaded L dg Y i u q b = .ok (.Err .State, s) ∧
    Runs (s.project t) (Matrix.read (Matrix.sizes s.plan.class) (bytes t.val) (planOf s.plan).n) (fun r _ => r = (.Err .State, s)) ∧
    s.projected Y i = .ok (.Err .State, s) ∧ session.Session.impl.early s L t dg = .ok (.Err .State, s) ∧ s.test_early L dg Y i = .ok (.Err .State, s, L) ∧
    s.multiply L = .ok (.Err .State, s) ∧ s.multiplied b = .ok (.Err .State, s)

/-- **The small calls are those of the text**, on the laws of residues, pairs, classes, bytes and marks. -/
def Small : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Class.Laws] [GlazeSamples.Packed.Laws] [GlazeSamples.Load.Laws], Base
/-- **The steps of a session are those of the text**, on the laws of the layers below. -/
def Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide] [Class.Laws] [Ring.Laws] [Matrix.Laws]
  [GlazeSamples.Wide.Laws] [GlazeSamples.Packed.Laws] [GlazeSamples.Tags.Laws modQ onQ IsZ] [GlazeSamples.Tags.Joins] [GlazeSamples.Inner.Laws]
  [GlazeSamples.Inner.Columns] [GlazeSamples.Beside.Laws] [GlazeSamples.Load.Laws], GlazeSamples.Bits → Laws text
/-- **In the text, Multiply needs both verdicts of the early test clear.** An early test that does not refuse owes a write, marks a partner if a digit test failed, and zeroes values, joined tags and
joined keys at its places. That it keeps z, rest, pair keys and the key of draws is seen by reading, and is not stated here. Multiply passes only on an admitted load with both verdicts clear. Samples under 2^148 and counters under 256, in lists of their lengths, are read back.
In a list that holds all elements, each place of an element of the own rank has its entry in the part for this rank. Statement/Carries says more. -/
def Meaning : Prop := ∀ [Ext],
  (∀ σ l dg y i w σ', (testEarly σ l dg y i).run = some (.ok (w, σ')) → w.2.owed ∧ (σ'.failed → ∃ j ∈ σ.partners, w.2.marks.testBit j) ∧
    (∀ v ∈ σ'.held, ∀ k < σ.plan.first 0, v[k]! = 0) ∧ ∀ m ∈ σ'.tags ++ σ'.keys, ∀ k < σ.plan.first 0, m.joined[k]! = 0) ∧
  (∀ σ l y, (multiply σ l).run = some (.ok y) → σ.admitted l = .ok () ∧ σ.failed = false ∧ σ.off = false) ∧
  (∀ a b c : List ℕ, (∀ x ∈ a ++ b, x < 2 ^ 148) → c.length = 20 * ((a.length + b.length + 27) / 28) → (∀ t ∈ c, t < 256) →
    opened a.length b.length (GlazeSamples.Packed.samples 148 a) (GlazeSamples.Packed.samples 148 b ++ GlazeSamples.Packed.counters c) = some (a ++ b, c)) ∧
  ∀ (σ : Sess) (v : List ℕ) count, σ.pairs.place < σ.size → ∀ k, σ.Owns count k →
    ((ranked count σ.size σ.pairs.place).flatMap fun e => (v.drop (256 * e)).take 256)[σ.within k]! = v[k]! ∨ v.length < 256 * count
end Session

end Refine.GlazeLevers
