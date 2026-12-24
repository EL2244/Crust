import Refine.SeedEngine.Statement.Relay
/-! # Plans that grow

Section 11 of specs/seed-engine.md, with the guards and seals of section 12: when a plan of a run extends an earlier one, which check ends
in a round, and the coordinator's start and growth. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Lines and checks without the marks that serve tests alone. -/
def bareLines (P : Plan) : List Line := P.lines.val.map fun l => { l with rule := 0#u64 }
def bareChecks (P : Plan) : List runs.Checked := P.checks.val.map fun c => { c with rule := 0#u64 }

/-- The checks of a firm plan, without these marks, and its bare places. -/
def tallies (P : Plan) : List program.firm.Tallied := P.firm.elim [] (·.tallies.val)
def bareTallies (P : Plan) : List program.firm.Tallied := (tallies P).map fun c => { c with rule := 0#u64 }
def IsBare (P : Plan) (p : ℕ) : Prop := ∃ F ∈ P.firm, p ∈ nats F.bare.val
/-- Both plans are firm or neither is. Earlier tallies and bare places stand, and new tallies take their weights after round done or later. -/
structure ExtendsFirm (new old : Plan) (done : ℕ) : Prop where
  kind : new.firm.map (·.audit) = old.firm.map (·.audit)
  tallies : bareTallies old <+: bareTallies new ∧ ∀ c ∈ (tallies new).drop (tallies old).length, ∀ t ∈ c.tests.val, done ≤ t.weighed.val
  bare : ∀ p < old.steps.val.length, IsBare new p ↔ IsBare old p
  fixed : ∀ a ∈ new.firm, ∀ b ∈ old.firm, a.span = b.span ∧ (a.wide = b.wide ∨ b.wide.val = 0) ∧
    (a.appended = b.appended ∨ b.appended.2.val = 0 ∧ done < a.appended.1.val)
/-- Both plans have the same guards or none, and only new places are newly sealed by the word of the program. -/
def ExtendsSeals (new old : Plan) : Prop := match new.seals, old.seals with
  | some a, some b => a.guards = b.guards ∧ a.lean = b.lean ∧ b.forced.val <+: a.forced.val ∧
      ∀ p ∈ a.forced.val.drop b.forced.val.length, old.steps.val.length ≤ p.val
  | none, none => True
  | _, _ => False

/-- The earlier part stands unchanged. No new place lies in a round up to done, and no new given wire, public vector or weight stands
before the reply to round done. The lists of rounds count by their number alone, and the limit of 255 rounds is a rule of grow.
New regions, new lines, new masks and the rounds of new Verdicts and commits are not read, nor are ties, numbers, factors, factors_ready, own_wires, link,
weighed, folds and covered, nor locks, summed and owners of a firm plan, nor the switch that seal sets.
So a later plan may repeat an old region, put a new mask on an old piece, or add a check, even an empty one, that takes the round of an
old Verdict. A check whose Verdict lies in a past round can take the seal off an old open place of the next round, and no claim says that a
sealed place stays sealed. By Grown the builder adds no wire to an old region and no check in the round of an old Verdict. By Ranged its regions of two classes or positions
share no block, and no claim says so of the regions in one range. -/
structure Extends (new old : Plan) (done : ℕ) : Prop where
  runs : new.run = true ∧ old.run = true ∧ new.terms = old.terms ∧ new.parties = old.parties ∧ rounds old ≤ rounds new
  earlier : old.nodes.val <+: new.nodes.val ∧ old.steps.val <+: new.steps.val ∧ old.publics.val <+: new.publics.val ∧
    old.regions.val <+: new.regions.val ∧ bareLines old <+: bareLines new ∧ bareChecks old <+: bareChecks new
  steps : ∀ s ∈ new.steps.val.drop old.steps.val.length, done < s.round.val
  nodes : ∀ n ∈ new.nodes.val.drop old.nodes.val.length, n.op = .Given → done ≤ n.ready.val
  publics : ∀ u ∈ new.publics.val.drop old.publics.val.length, done ≤ u.ready.val
  checks : ∀ c ∈ new.checks.val.drop old.checks.val.length, ∀ f ∈ c.folds.val, done ≤ f.weighed.val
  kinds : ExtendsFirm new old done ∧ ExtendsSeals new old

/-- extends returns on all pairs of plans and decides this relation. -/
def Extending : Prop := ∀ new old (done : Usize), runs.Plan.extends new old done ⦃ b => (b = true ↔ Extends new old done.val) ⦄

/-- The calls on the Verdict of a round. -/
def Verdicts : Prop := Words64 → ∀ P (r : Usize), runs.Plan.verdict_in P r ⦃ c => c.map (·.val) = verdictIn P r.val ⦄ ∧
  runs.Plan.rings_in P r ⦃ l => l.val = ringsIn P r.val ⦄ ∧
  ((∀ ring ∈ ringsIn P r.val, CheckRing ring) → (ringsIn P r.val).length < cap → runs.Plan.tail P r ⦃ n => n.val = tailBytes P r.val ⦄)

/-- open starts before round 1. grow takes a plan that extends the present one past the rounds that were answered, if the coordinator does not wait for Join and
no refused message has stopped it, and else refuses
and changes nothing. Relays claims round and the getters, on plain plans. -/
def RelayGrows : Prop := Words64 → ∀ P,
  (∀ id, relay.Relay.open P id ⦃ c => Coordinates P c ⟨bytes id.val, some 1, fun _ => .none⟩ ⦄) ∧
  ∀ c x P', rounds P < cap → Coordinates P c x → relay.Relay.grow c P' ⦃ e c' =>
    if ∃ r ∈ x.next, 1 ≤ r ∧ r ≤ rounds P + 1 ∧ Extends P' P (r - 1) then
      e = .Ok () ∧ Coordinates P' c' { x with publics := fun p => if p < P.publics.val.length then x.publics p else .none }
    else e = .Err .Order ∧ c' = c ⦄

end Refine.SeedEngine.Batch
