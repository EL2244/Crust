import Refine.SeedEngineFirm.Statement.Plans
import Refine.SeedEngineFirm.Statement.Vectors
import Refine.SeedEngineFirm.Statement.Tally
/-! # The state of a party in a firm batch or run

Section 3 of specs/exact-robust.md: the claims of a check in work, the open tally, and how the code holds them. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.program.firm (Test)
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)

/-! ## Claims in work -/
/-- The claims of all slots in one check ring. -/
inductive Spread
  | k (σ : Slots.Claims K)
  | f (σ : Slots.Claims F)
  | p (σ : Slots.Claims P26)
  | wide (a : (n : ℕ) × Slots.Claims (Lam n))
namespace Spread
@[match_pattern] abbrev l (n : ℕ) (σ : Slots.Claims (Lam n)) : Spread := .wide ⟨n, σ⟩
variable (P : Plan) (t : Test) (x : Mem)
/-- The claims under weights from the coins τ. -/
def first (τ : Tape) : Option Spread := match t.ring with
  | .K => (Slots.first fieldK P t x false τ 0).map (.k ·.1)
  | .F => (Slots.first fieldF P t x false τ 0).map (.f ·.1)
  | .L n => (Slots.first (fieldL (deg P) n.val) P t x false τ 0).map (.l n.val ·.1)
  | _ => (Slots.first fieldP P t x false τ 0).map (.p ·.1)
/-- What sender j hands in at level l, and for the place of Open in slot s. -/
def values (l j : ℕ) : Spread → Vec
  | .k σ => .k (Slots.values fieldK P t σ x l j)
  | .f σ => .f (Slots.values fieldF P t σ x l j)
  | .p σ => .p26 (Slots.values fieldP P t σ x l j)
  | .l n σ => .two n (Slots.values (fieldL (deg P) n) P t σ x l j)
def left (s : ℕ) : Spread → Vec
  | .k σ => .k [Slots.left fieldK σ x s]
  | .f σ => .f [Slots.left fieldF σ x s]
  | .p σ => .p26 [Slots.left fieldP σ x s]
  | .l n σ => .two n [Slots.left (fieldL (deg P) n) σ x s]
/-- The claims after level l, unless its coin is a node. -/
def fold (l : ℕ) (τ : Tape) : Spread → Option (Option Spread)
  | .k σ => (Slots.fold fieldK P t σ x l τ 0).map (·.1.map .k)
  | .f σ => (Slots.fold fieldF P t σ x l τ 0).map (·.1.map .f)
  | .p σ => (Slots.fold fieldP P t σ x l τ 0).map (·.1.map .p)
  | .l n σ => (Slots.fold (fieldL (deg P) n) P t σ x l τ 0).map (·.1.map (.l n))
/-- m_j in one ring: the weight at slot 0 times the word, plus the terms on the tested wires. -/
def totalIn {R T : Type} [CommRing R] (C : Field R T) (σ : Slots.Claims R) (j : ℕ) (gap word : Vec) : R :=
  C.weight P.terms (preparers P) j 0 * (C.values word).getD 0 0 + (Slots.terms C P t σ x j (C.values gap)).sum
def total (j : ℕ) (gap word : Vec) : Spread → Vec
  | .k σ => .k [totalIn P t x fieldK σ j gap word]
  | .f σ => .f [totalIn P t x fieldF σ j gap word]
  | .p σ => .p26 [totalIn P t x fieldP σ j gap word]
  | .l n σ => .two n [totalIn P t x (fieldL (deg P) n) σ j gap word]
/-- The code holds the claims after l levels, in the ring of the test. -/
def Held (l : ℕ) : check.slots.Sides → Spread → Prop
  | .K v, .k σ => t.ring = .K ∧ Slots.Sides fieldK P t l v.val σ
  | .F v, .f σ => t.ring = .F ∧ Slots.Sides fieldF P t l v.val σ
  | .P v, .p σ => t.ring = .P26 ∧ Slots.Sides fieldP P t l v.val σ
  | .L v, .l n σ => (∃ a, t.ring = .L a ∧ a.val = n) ∧ Slots.Sides (fieldL (deg P) n) P t l v.val σ
  | _, _ => False
end Spread

/-! ## The state -/
/-- Ring number i of check number c. -/
def testAt (P : Plan) (c i : ℕ) : Test := (tallies P)[c]!.tests.val[i]!
/-- Claims in work, with the numbers of their check and ring and the levels that they have passed. -/
structure Work where
  (check ring level : ℕ)
  claims : Spread
/-- The open tally: its name and digest, the own entry, the root once it is taken, and whether the entry was revealed. -/
structure Tally where
  (label view entry : Bytes)
  root : Option Bytes
  revealed : Bool
/-- A party with its keys of sets, its phase, the digests and own messages so far, its passes, the key u, u' of its salts, the open
tally, the claims in work, the public bytes of a reply, and the count of questions once the batch is opened. -/
structure Member extends Online where
  crew : Option Crew
  phase : Phase
  (views sent : List Bytes)
  passed : List Bool
  key : Bytes × Bytes
  tally : Option Tally
  works : List Work
  more : Bytes
  asked : Option ℕ
def IsTally (a : run.firm.Pending) (y : Tally) : Prop := bytes a.«name».val = y.label ∧ bytes a.view.val = y.view ∧
  bytes a.entry.val = y.entry ∧ a.root.map (bytes ·.val) = y.root ∧ a.revealed = y.revealed ∧ y.entry.length < cap
def IsWork (P : Plan) (a : Usize × Usize × check.slots.Spread) (w : Work) : Prop := a.1.val = w.check ∧ a.2.1.val = w.ring ∧
  w.check < (tallies P).length ∧ w.ring < (ringsOf P w.check).length ∧ Spread.Held P (testAt P w.check w.ring) w.level a.2.2 w.claims
/-- The firm part of the state of the code. -/
structure IsState (s : run.firm.State) (x : Member) : Prop where
  fixed : s.crew = x.crew ∧ s.phase = x.phase ∧ s.coins.val.map (bytes ·.val) = [x.key.1, x.key.2] ∧ bytes s.appended.val = x.more
  logs : s.views.val.map (bytes ·.val) = x.views ∧ s.sent.val.map (bytes ·.val) = x.sent ∧ s.passed.val = x.passed
  tally : Option.Rel IsTally s.pending x.tally
  works : List.Forall₂ (IsWork x.plan) s.spreads.val x.works
/-- The state of the code holds x. -/
structure Acts (r : run.Run) (x : Member) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.stage = x.stage ∧ r.done.val = x.done ∧ bytes r.kept.val = x.kept ∧ bytes r.lists.val = x.lists
  store : Stands x.plan r.store x.mem
  link : Option.Rel (IsLinked x.plan) r.link x.link ∧
    ∀ y ∈ x.link, x.plan.link.isSome ∧ y.factors.length = x.plan.factors.val.length ∧
      (y.coin.isSome → ∀ l ∈ x.plan.link, l.after.val + 3 ≤ x.done)
  waiting : r.waiting.val.map (nats ·.val) = x.waiting ∧ rounds x.plan < x.waiting.length ∧ x.waiting.length ≤ cap ∧
    ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  tables : (x.plan.run → r.dropped.val.map (nats ·.val) = List.replicate x.waiting.length []) ∧ nats r.given.val = givens x.plan
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  bounds : x.me ∈ listed (preparers x.plan) ∧ x.done ≤ rounds x.plan ∧
    (x.stage = .Sent → x.done < rounds x.plan ∧ x.lists.length = ownSize x.toParty)
  unused : r.claims.val = [] ∧ x.claims = [] ∧ r.coins = none ∧ x.coins = none ∧ r.active.val = [] ∧ x.pending = [] ∧
    (r.z.val = [] ∨ 0 < firmBits x.plan ∧ ArePowersL (deg x.plan) (firmBits x.plan) r.z.val)
  names : r.names.val.map (bytes ·.val) = x.names
  seals : r.print.map (bytes ·.val.val) = x.print ∧ x.print = none ∧ bytes r.sum.val.val = x.sum
  firm : (∃ s, r.firm = some s ∧ IsState s x) ∧ r.dead.map (·.asked.val) = x.asked
  crew : ∀ c ∈ x.crew, Manned x.plan.terms c ∧ x.plan.run = false
  logs : x.views.length = x.done + 1 ∧ x.views[0]! = x.rid ∧ x.views[x.done]! = x.g ∧ 1 ≤ x.sent.length ∧ x.sent.length ≤ x.done + 2 ∧
    (x.stage = .Ready ∨ x.stage = .Prepared → x.sent.length ≤ x.done + 1) ∧ x.passed.length < cap ∧ x.works.length < cap
  joining : x.phase = .Joining → x.plan.run = false ∧ x.done = 0 ∧ x.sent.length = 1

end Refine.SeedEngineFirm
