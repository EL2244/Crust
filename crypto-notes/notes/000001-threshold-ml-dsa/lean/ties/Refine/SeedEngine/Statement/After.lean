import Refine.SeedEngine.Statement.Run
import Refine.SeedEngine.Statement.Growth
import Refine.SeedEngine.Statement.InRange
/-! # A party in a run

Section 11 of specs/seed-engine.md, with the guards and the print of section 12: the start of a run, its growth, and checks whose Verdict
rides on a round. A run has no link, and its checks lie in K, F and the ring of p^26 elements. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-! ## Plans -/
/-- Ring number i of check number c. -/
def foldsAt (P : Plan) (c i : ℕ) : Folds := (checkOf P c).folds.val[i]!
/-- p is a place of this ring and count. -/
def HasRoom (P : Plan) (p : ℕ) (ring : Ring) (count : ℕ) : Prop :=
  p < P.steps.val.length ∧ (step P p).ring = ring ∧ (step P p).count.val = count
/-- The lines, levels, Open and blinds of one ring of a check. The list of blinds has no more wires than there are slots, and each wire has lanes for all
holders. The slots of these wires are not read. -/
def DueOk (P : Plan) (f : Folds) : Prop :=
  CheckRing f.ring ∧ (∀ i ∈ Check.order f, i < P.lines.val.length) ∧ f.levels.val.length = f.blocks.val.length ∧
  (∀ l < f.blocks.val.length, HasRoom P (nats f.levels.val)[l]! f.ring (2 * Check.blocks f l - 2)) ∧
  (∀ a ∈ f.last, f.blocks.val ≠ [] ∧ HasRoom P a.2.val f.ring 1) ∧
  f.tested.val ≤ 2 ∧ Check.testedCount f = f.tested.val * (1 + f.further.val.length) ∧ f.further.val.length < P.terms.slots.val ∧
  ∀ w ∈ f.blinds :: f.further.val, IsWire P w.val f.ring (f.tested.val * P.terms.n.val)
/-- The rules on the plan of a run that these calls need. They do not say that regions are disjoint, and they omit the rule on
senders (Full.Admitted), the rule on guards (Guarding.Rule), 3f + 1 members where checks do not fold, and that a check starts after the last Verdict. -/
structure Running (P : Plan) : Prop where
  plain : Plain P ∧ P.run = true
  draw : Drawable P ∧ ∀ G ∈ P.regions.val, G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short
  check : Check.CheckOk P
  ready : ∀ n ∈ P.nodes.val, n.ready.val < cap
  checks : ∀ c ∈ P.checks.val, c.folds.val.length ≤ 3 ∧ c.regions.1.val ≤ c.regions.2.val ∧ c.regions.2.val ≤ P.regions.val.length ∧
    c.wires.2.val ≤ P.nodes.val.length ∧ ∀ f ∈ c.folds.val, DueOk P f

/-- Region r has a number from a up to b, the stream u and the name i. -/
def Among (P : Plan) (u : Use) (i a b r : ℕ) : Prop := a ≤ r ∧ r < b ∧ (region P r).stream = u ∧ (region P r).«name».1.val = i
/-- The sum over the slots s of L_{j,s} times the blinds of holder v times the tested wires. -/
def blindSum (P : Plan) (m : Mem) (j : ℕ) (f : Folds) (tested : Vec) (v : ℕ) : Vec :=
  let n := f.tested.val
  let blinds (s : ℕ) := m.points (nats (f.blinds :: f.further.val))[s]!
  let slots := Finset.range (1 + f.further.val.length)
  if f.ring = .K then .k [∑ s ∈ slots, dot ((blinds s).ks.drop (n * v)) ((tested.ks.drop (n * s)).take n) * weightE P.terms (preparers P) j s]
  else if f.ring = .P26 then
    .p26 [∑ s ∈ slots, dot ((blinds s).ts.drop (n * v)) ((tested.ts.drop (n * s)).take n) * inP (weight pointS (-s) (preparers P) j)]
  else .f [∑ s ∈ slots, dot ((blinds s).fs.drop (n * v)) ((tested.fs.drop (n * s)).take n) * inF (weightQ (preparers P) j s)]
def BlindsThere (f : Folds) (m : Mem) : Prop := ∀ w ∈ f.blinds :: f.further.val, (m.points w.val).There

/-! ## The state -/
/-- A claim whose Verdict is due: the numbers of its check and of its ring there, the levels that it has passed, and the claim. -/
structure Pending where
  (check ring level : ℕ)
  claim : Check.Claimed
def Pending.folds (a : Pending) (P : Plan) : Folds := foldsAt P a.check a.ring
/-- By check, and then by ring. -/
def Pending.Before (a b : Pending) : Prop := a.check < b.check ∨ (a.check = b.check ∧ a.ring < b.ring)
/-- The list of the code holds these claims, in their order. -/
def Pends (P : Plan) (l : List run.after.Active) (a : List Pending) : Prop :=
  a.Pairwise (fun u v => ¬ v.Before u) ∧ List.Forall₂ (fun u v => u.check.val = v.check ∧ u.ring.val = v.ring ∧
    v.check < P.checks.val.length ∧ v.ring < (checkOf P v.check).folds.val.length ∧ Check.Claims P (v.folds P) v.level u.claim v.claim) l a
/-- A party with the names of the attempts and the claims that are due. -/
structure Online extends Party where
  names : List Bytes
  pending : List Pending
/-- The state of the code holds x. A run has no link and drops no points after a round. -/
structure Drives (r : run.Run) (x : Online) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.stage = x.stage ∧ r.done.val = x.done ∧ bytes r.kept.val = x.kept ∧ bytes r.lists.val = x.lists
  store : Stands x.plan r.store x.mem
  coins : Option.Rel (fun s c => Gives s c.1 c.2) r.coins x.coins
  waiting : r.waiting.val.map (nats ·.val) = x.waiting ∧ rounds x.plan < x.waiting.length ∧ x.waiting.length ≤ cap ∧
    ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  tables : r.dropped.val.map (nats ·.val) = List.replicate x.waiting.length [] ∧ nats r.given.val = givens x.plan
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  bounds : x.me ∈ listed (preparers x.plan) ∧ x.done ≤ rounds x.plan
  unused : r.link = none ∧ x.link = none ∧ r.claims.val = [] ∧ x.claims = [] ∧ r.z.val = []
  names : r.names.val.map (bytes ·.val) = x.names
  pending : Pends x.plan r.active.val x.pending ∧ x.pending.length < cap
  seals : r.firm = none ∧ r.print.map (bytes ·.val.val) = x.print ∧ bytes r.sum.val.val = x.sum

namespace Online
abbrev Move (α : Type) := Except Abort α × Online
variable (aes : Cipher) (k : keys.Keys) (x : Online)
/-- A stop erases what Party.stop erases, and the claims that are due. Each refusal stops the run. -/
def stop : Online := { x with toParty := x.toParty.stop, pending := [] }
def ends {α : Type} (a : Move α) : Move α := match a.1 with
  | .ok _ => a
  | .error _ => (a.1, a.2.stop)

/-! ## Growth -/
/-- Room for all that the plan P adds. A new sum of bits waits for its round, or for the present one if its round is past. -/
def room (P : Plan) : Online :=
  let old := x.plan
  let new := List.range' old.nodes.val.length (P.nodes.val.length - old.nodes.val.length)
  let due (w : ℕ) := max (node P w).ready.val x.done
  let upTo (n : ℕ) (v : ℕ → Vec) (i : ℕ) : Vec := if i < n then v i else .none
  let mem : Mem := ⟨upTo old.nodes.val.length x.mem.points, upTo old.nodes.val.length x.mem.values,
    upTo old.publics.val.length x.mem.publics, upTo old.steps.val.length x.mem.handed, []⟩
  let waiting := (List.range ((new.map (due · + 1)).foldr max (max x.waiting.length (rounds P + 1)))).map fun r =>
    x.waiting.getD r [] ++ new.filter fun w => Local (node P w).op ∧ due w = r
  { x with plan := P, mem, waiting }
/-- The masks of the regions from number a on, each from the stream under the name of its attempt. -/
def masks (a : ℕ) : Move Unit :=
  let b := x.plan.regions.val.length
  if ∃ r, a ≤ r ∧ r < b ∧ x.names.length ≤ (region x.plan r).«name».1.val then (.error .Order, x) else
  let mem := (List.range x.names.length).foldl (init := x.mem) fun m i => drawnOn aes x.plan k x.names[i]! (Among x.plan .RunMask i a b) m
  (.ok (), { x with mem })
/-- A party takes a plan after the start or after a reply. -/
def grow (P : Plan) : Move Unit :=
  ends (if x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done then (x.room P).masks aes k x.plan.regions.val.length else (.error .Order, x))
/-- The start of a run with the name g_0. -/
def start (id : Bytes) (names : List Bytes) (P : Plan) : Except Abort Online :=
  if names.Nodup ∧ P.run = true ∧ P.terms = k.terms ∧ (preparers P).testBit k.me.val ∧ GuardedAs P k then
    let none' (_ : ℕ) : Vec := .none
    let a := masks aes k (room ⟨⟨{ P with nodes := .new _ }, k.me.val, bytes k.«name».val, id, id, .Ready, 0, ⟨none', none', none', none', []⟩,
      none, [], none, [], [], [], printOf k, List.replicate 32 0⟩, names, []⟩ P) 0
    a.1.map fun _ => a.2
  else .error .Order

/-! ## Checks -/
/-- The levels of round r, on the coins t from place i on. It gives whether no coin is a node, the claims and the next place of t. -/
def fold (r : ℕ) (t : Tape) (i : ℕ) : Halts (Bool × List Pending × ℕ) :=
  x.pending.foldlM (init := (true, [], i)) fun a c =>
    let f := c.folds x.plan
    if a.1 then do
      need (f.weighed.val < r)
      if r - f.weighed.val ≤ f.levels.val.length then do
        need (c.level = r - f.weighed.val - 1 ∧ Check.GroupsThere x.plan f x.mem c.level ∧ Check.KeptThere x.plan f x.mem c.level)
        let b ← draws (Check.foldAt x.plan f x.mem c.level t a.2.2 c.claim)
        pure (b.1.isSome, a.2.1 ++ [b.1.elim c fun σ => { c with level := c.level + 1, claim := σ }], b.2)
      else pure (true, a.2.1 ++ [c], a.2.2)
    else pure (false, a.2.1 ++ [c], a.2.2)
/-- The claim of ring i of check c, if its weights come from the coins of the last round. -/
def weigh (c i : ℕ) : Halts Online := match x.coins with
  | none => pure x
  | some t => if (foldsAt x.plan c i).weighed.val = x.done then do
      need (Check.RowsThere x.plan (foldsAt x.plan c i) x.mem ∧ x.pending.length + 1 < cap)
      let b ← draws (Check.batch x.plan (foldsAt x.plan c i) x.mem t.1 t.2)
      let a : Pending := ⟨c, i, 0, b.1⟩
      pure { x with coins := some (t.1, b.2), pending := x.pending.filter (·.Before a) ++ a :: x.pending.filter (¬ ·.Before a) }
    else pure x
/-- The values of the next level of a claim, and the point of X before Open. -/
def handIn (m : Mem) (c : Pending) : Halts Mem := do
  let f := c.folds x.plan
  let l := x.done - f.weighed.val
  need (f.weighed.val ≤ x.done)
  let m ← if l < f.levels.val.length then do
      need (c.level = l ∧ Check.GroupsThere x.plan f m l)
      pure { m with handed := update m.handed (nats f.levels.val)[l]! (Check.values x.plan f m l c.claim) }
    else pure m
  f.last.elim (pure m) fun a => if (step x.plan a.2.val).round.val = x.done + 1 then do
      need (c.level = f.blocks.val.length)
      pure { m with handed := update m.handed a.2.val (Check.left x.plan m c.claim) }
    else pure m
/-- The engine's steps on checks before a message. -/
def prepare : Halts Online := do
  let x ← (List.range x.plan.checks.val.length).foldlM (init := x) fun y c =>
    (List.range (checkOf x.plan c).folds.val.length).foldlM (init := y) fun z i => z.weigh c i
  let m ← x.pending.foldlM x.handIn x.mem
  pure { x with mem := m }
/-- Algorithm 5 for check c, on the digest of the round before. It gives the bytes that end the message. -/
def judge (c : ℕ) : Halts (Bytes × Online) := do
  let P := x.plan
  let C := checkOf P c
  let i := C.«name».val
  let m := drawnOn aes P k x.names[i]! (Among P .RunBlind i C.regions.1.val C.regions.2.val) x.mem
  let mine := x.pending.filter (·.check = c)
  let rings := C.folds.val.map (·.ring)
  let others := (listed (preparers P)).erase x.me
  let toward (v : ℕ) : Option Bytes :=
    (covered k rings v x.g others (mine.map fun a => blindSum P m x.me (a.folds P) (Check.tested P (a.folds P) m a.claim) v)).map fun l =>
      (List.zipWith (encode (deg P)) rings l).flatten
  need (i < x.names.length ∧ mine.map (·.ring) = List.range rings.length ∧
    ∀ a ∈ mine, a.level = (a.folds P).blocks.val.length ∧ Check.OpenThere P (a.folds P) m ∧ BlindsThere (a.folds P) m)
  let out ← draws (others.mapM toward)
  let kept ← draws (toward x.me)
  let points (w : ℕ) : Vec := if C.wires.1.val ≤ w ∧ w < C.wires.2.val then .none else m.points w
  pure (out.flatten, { x with kept, pending := x.pending.filter (·.check ≠ c), mem := { m with points } })
/-- The bytes that follow the places in the message of the next round. -/
def tail : Halts (Bytes × Online) := (verdictIn x.plan (x.done + 1)).elim (pure ([], x)) (x.judge aes k)
/-- The test of the sums that end the reply to round r. -/
def judged (r : ℕ) (reply : Bytes) : Move Unit :=
  if verdictIn x.plan r = none then (.ok (), x) else
  match negated (ringsIn x.plan r) (reply.drop (reply.length - tailBytes x.plan r)) with
  | none => (.error .Malformed, x)
  | some b => (if b = x.kept then .ok () else .error .Test, { x with kept := [] })
end Online

/-! ## Claims -/
abbrev Done : Unit → Unit → Prop := fun _ _ => True

/-- open returns on all names, and grow returns if the old plan and the new one keep Running. -/
def StartsRuns : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k P, Either k → Running P →
  (∀ id (names : Slice (Array U8 64#usize)), run.after.Run.open k id names P ⦃ o =>
    Matches Drives o (Online.start aes k (bytes id.val) (names.val.map (bytes ·.val)) P) ⦄) ∧
  ∀ r x, Running x.plan → Drives r x → run.after.Run.grow r k P ⦃ o r' => Matches Done o (x.grow aes k P).1 ∧ Drives r' (x.grow aes k P).2 ⦄

/-- The caller may still give what round n + 1 reads. -/
def StillOpen (r : run.Run) (n : Usize) : Prop := (r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val ≤ n.val
/-- The calls that read and give elements of the ring modulo p and lists of lane numbers, on the fields of the code alone. A gift changes
one cell of the store. -/
def GivesShort : Prop := ∀ (r : run.Run) (i : Usize),
  (∀ h : i.val < r.store.points.val.length, run.Run.p r i ⦃ l => l.val = match r.store.points.val[i.val] with
    | .P v => v.val
    | _ => [] ⦄) ∧
  (∀ l, i.val < r.store.points.val.length → IsWire r.plan i.val .P26 l.val.length → (node r.plan i.val).op = .Given → RedPs l.val →
    StillOpen r (node r.plan i.val).ready → run.Run.give_p r i l ⦃ r' =>
      r'.store.points.val = r.store.points.val.set i.val (.P l) ∧ r' = { r with store.points := r'.store.points } ⦄) ∧
  ∀ l, i.val < r.store.publics.val.length → i.val < r.plan.publics.val.length → (shown r.plan i.val).given →
    (shown r.plan i.val).count.val = l.val.length → StillOpen r (shown r.plan i.val).ready → run.Run.give_picks r i l ⦃ r' =>
      r'.store.publics.val = r.store.publics.val.set i.val (.Residues l) ∧ r' = { r with store.publics := r'.store.publics } ⦄
/-- **Points and values out of range do not come in.** reduced gives its vector back if it is in range, and else panics. So on all states,
in batches and runs, these eight calls return on vectors in range alone. -/
def TakesInRange : Prop := (∀ d ring, store.Data.reduced d ring = if InRange ring d then .ok d else .fail .assertionFailure) ∧
  ∀ (r r' : run.Run) (i : Usize),
    (∀ l, (run.Run.give_residues r i l = .ok r' → InRange (node r.plan i.val).ring (.Residues l)) ∧
      (run.Run.enter_residues r i l = .ok r' ∨ run.Run.hand_residues r i l = .ok r' → Red l.val)) ∧
    (∀ l, run.Run.give_f r i l = .ok r' ∨ run.Run.hand_f r i l = .ok r' → RedF l.val) ∧ (∀ l, run.Run.give_p r i l = .ok r' → RedPs l.val) ∧
    ∀ l, (run.Run.give_primes r i l = .ok r' → RedP l.val) ∧ (run.Run.give_large r i l = .ok r' → Large.RedP l.val)

end Refine.SeedEngine.Batch
