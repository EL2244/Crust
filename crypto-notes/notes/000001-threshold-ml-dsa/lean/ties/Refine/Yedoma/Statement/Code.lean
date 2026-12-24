import Refine.Yedoma.Statement.Laws
import Refine.SeedEngine.Statement.Grown
import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Statement.Safe
import Rust.YedomaEngine.Models.Code
/-! # The engine's code meets the laws

The programs are those that calls build, and the runs are those that a party reaches, in the sense of Refine.SeedEngine. A net is read
off the plan of such a state, but for the rules of its vectors and the content of its ties, which the sight leaves free. So the claims on
panics reach the code, and the clauses on values (LayoutTrue, Valued, DealBuilt, Opens and the rules of single calls) do not. -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire)

/-! ## Streams -/
/-- A good string follows place i, and within 1,024 bytes if i lies under 2^56. -/
def Soon (i : ℕ) (a : Option (ℕ × ℕ)) : Prop := ∃ x ∈ a, i < 2 ^ 56 → x.2 ≤ i + 1024
/-- This holds at each place for q, 1021, 43253760 q + 1 and 60392640 q + 1. -/
def DenseTape (t : Tape) : Prop := ∀ i, Soon i (belowQ t i) ∧ Soon i (belowWide t i) ∧ Soon i (Large.belowP t i) ∧ Soon i (belowP t i)
/-- Each stream of the two hash functions is dense. This is not proved of the hashes. It asks the gap for all keys, labels and inputs, so it
is false of a random oracle. It is plausible of the sponge by a count alone: a state of 1,600 bits gives at most 136 · 2^1600 windows,
and each misses with chance under 2^-2006 if its strings are independent, which gives under 2^-398 misses. Short cycles of the permutation repeat strings and add about 2^-263 in all. -/
def Dense : Prop := ∀ key label x, DenseTape (prf key label x) ∧ DenseTape (oracle label x)

/-! ## Nets of plans and programs -/
/-- Wire w of the plan gets its points in this way. -/
def Comes (P : Plan) (w : Wire) (y : Node) : Prop := let x := node P w.val
  match y.made with
  | .drawn => (∃ G a, x.op = .Drawn G a) ∧ x.known = y.known
  | .given => x.op = .Given ∧ x.known = 0#u32
  | .ofSet => (∃ U, x.op = .OfSet U) ∧ x.known = y.known
  | .input => x.op = .Shown ∧ x.known = y.known ∧ ∃ s ∈ P.steps.val, s.out = some w ∧ ∃ j, s.kind = .Input j
  | .kept => x.op = .Shown
  | .formed => Local x.op ∧ ∀ U, x.op ≠ .OfSet U
/-- The plan has the vectors, public vectors, sum places and guards of the net. A reply is that of a place with no mask. -/
structure Pictures (P : Plan) (n : Net) : Prop where
  fixed : P.terms = n.terms ∧ P.parties = n.parties ∧ P.run = n.run
  nodes : ∀ w, ∀ y ∈ n.node w, IsWire P w.val y.ring y.count ∧ (y.ring = .Bit ∨ y.ring = .Residue ∨ y.ring = .Short) ∧ y.count < lanes ∧
    (node P w.val).ready.val = y.ready ∧ (y.output → (node P w.val).output) ∧ Comes P w y
  shown : ∀ u, ∀ y ∈ n.shown u, let x := shown P u.val
    u.val < P.publics.val.length ∧ x.ring = y.ring ∧ x.count.val = y.count ∧ y.count < lanes ∧ x.ready.val = y.ready ∧ x.given = !y.reply ∧
      (y.reply → ∃ s ∈ P.steps.val, s.public = some u ∧ s.mask = none ∧ (s.kind = .Open ∨ s.kind = .Sum) ∧ s.round.val = y.ready)
  sums : ∀ p, ∀ y ∈ n.sum p, IsPlace P p.val .Sum .Residue y.1 ∧ (step P p.val).round.val = y.2
  guards : (P.seals.map fun S => (S.guards, S.lean)) = n.guards
/-- The plan lists the places of these replies, in these rounds, as sealed by the word of the program. -/
def Forces (P : Plan) (n : Net) : Prop :=
  ∀ u ∈ n.forced, ∃ S ∈ P.seals, ∃ i ∈ S.forced.val, i.val < P.steps.val.length ∧ (step P i.val).public = some u.1 ∧
    (step P i.val).round.val = u.2
/-- The program of size z shows the net. The size of Refine.SeedEngine starts at 2^28 + 2^26, above all lanes and rounds that calls name. -/
structure Shows (c : Program) (n : Net) (z : ℕ) : Prop where
  built : Full.Built c (2 ^ 28 + 2 ^ 26 + z) ∧ z ≤ room
  plan : Pictures c.plan n ∧ ∀ w, n.Has w → Full.Has c w.val
  ties : (∀ t, n.tie t ≠ none → t.val < c.plan.ties.val.length) ∧ ((List.range c.plan.ties.val.length).map (tied c.plan)).sum ≤ z
  early : ∀ e, ∀ y ∈ n.early e, let a := c.growth.ahead.val[e.val]!
    e.val < c.growth.ahead.val.length ∧ a.inner = dotOf y.1 y.2.1 y.2.2.1 ∧ n.Dots y.1 y.2.1 y.2.2.1 ∧
      (step c.plan a.place.val).round.val = y.2.2.2 ∧ y.2.2.2 ≤ n.last ∧ a.dot = Full.outerDot a.dot.left a.inner a.linear ∧
      (∀ w ∈ [a.dot.left.wire, a.linear], n.Has w ∧ n.ready [w] ≤ n.last) ∧
      ∀ u ∈ (step c.plan a.place.val).public, (shown c.plan u.val).ready.val ≤ n.last
  checks : (∀ k, ∀ v ∈ n.check k, k.val < c.plan.checks.val.length ∧ c.plan.checks.val[k.val]!.verdict.val = v) ∧ (n.refused → c.refused)
  last : (n.last = 0 ∨ ∃ s ∈ c.plan.steps.val, s.round.val = n.last) ∧ ∀ L ∈ c.plan.lines.val,
    (∀ w ∈ Full.lineWires L, (node c.plan w).ready.val ≤ n.last) ∧ ∀ u ∈ L.public, (shown c.plan u.val).ready.val ≤ n.last
  sources : c.refused = false → ∀ w, ∀ y ∈ n.node w, (y.made = .ofSet → c.growth.nodes.val ≤ w.val) ∧
    ∀ G a, (node c.plan w.val).op = .Drawn G a → G.val < c.plan.regions.val.length ∧ (region c.plan G.val).stream = .Source
  spent : (∀ s ∈ c.plan.steps.val, ∀ a ∈ s.also.val, a.1.val < c.plan.nodes.val.length) ∧
    ∀ k ∈ c.plan.checks.val, k.wires.2.val ≤ c.plan.nodes.val.length
  sealing : n.run → c.plan.seals.elim false (·.on) = n.sealing ∧ Forces c.plan n
/-- The plan with R rounds shows the net, and keeps the rules of a batch or of a run. -/
structure Planned (P : Plan) (n : Net) (R : ℕ) : Prop where
  plan : Pictures P n ∧ R = rounds P ∧ n.last ≤ R
  batch : n.run = false → RunOk P ∧ FlowOk P ∧ ((List.range P.ties.val.length).map (tied P)).sum ≤ room ∧ ∀ w, ∀ y ∈ n.node w,
    w.val < P.own_wires.val ∧ StandsBy P w.val y.ready ∧ (y.made = .drawn → DrawnFrom P w.val .Source)
  run : n.run → Running P ∧ FlowRun P ∧ R < 256 ∧ (∀ p, n.sum p = none) ∧ ∀ w, ∀ y ∈ n.node w,
    Stays P w.val ∧ (y.made = .given ∨ y.made = .kept ∨ y.made = .formed)
  forces : n.run → Forces P n

/-! ## Runs and relays -/
def stage : Stage → seed_engine.run.Stage
  | .joined => .Joined | .ready => .Ready | .sent => .Sent | .verdict => .Verdict | .passed => .Passed
/-- The state y of a preparer shows x. -/
def At (y : Party) (x : Seen) : Prop :=
  Planned y.plan x.net x.rounds ∧ y.Prepares ∧ y.me = x.me ∧ y.stage = stage x.stage ∧ y.done = x.done
/-- What a caller sees of the engine's code. A relay holds the replies of the rounds before its next step. -/
def sight [seed_engine.Ext] (aes : Cipher) : Sight where
  Sees := Shows
  Plans := Planned
  Runs r x := if x.net.run then ∃ y, Online.Reached aes y ∧ Drives r y ∧ At y.toParty x else ∃ y, Reached aes y ∧ Runs r y ∧ At y x
  Relays c n R k := ∃ P x, Planned P n R ∧ Coordinates P c x ∧ x.next = some k ∧
    ∀ s ∈ P.steps.val, s.round.val < k → s.mask = none → ∀ u ∈ s.public, (x.publics u.val).There

/-- **The calls that build a program, and those of the coordinator, meet their laws.** -/
def BuildsAndPasses : Prop := Words64 → ∀ [seed_engine.Ext] aes, Begins (sight aes) ∧ Passes (sight aes)
/-- **The calls on a party's run meet theirs on dense streams**, on plain and sealed keys. Some stream is dense. -/
def ServesOnDense : Prop := DenseTape (fun _ => 0) ∧
  (Words64 → Dense → ∀ [X : seed_engine.Ext] aes, Aes X aes → Aligns X → Starts (sight aes))
def Claim : Prop := BuildsAndPasses ∧ ServesOnDense

end Refine.Yedoma.Joined
