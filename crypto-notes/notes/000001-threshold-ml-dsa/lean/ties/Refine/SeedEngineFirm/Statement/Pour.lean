import Refine.SeedEngineFirm.Statement.Run
import Rust.SeedEnginePlan.Types
/-! # Filling an audit

Section 4 of specs/exact-robust.md: what pour and fill do to a memory. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Function (update)
open seed_engine.program.audit (Taken)

/-- All that the list t copies is there in u. -/
def AllThere (t : Taken) (u : Mem) : Prop :=
  (∀ a ∈ t.wires.val, (u.points a.1.val).There) ∧ ∀ a ∈ t.publics.val, (u.publics a.1.val).There
/-- Sets vector b of a family to vector a of another, or to nothing, for each pair in turn. -/
def pouredOn (good : Prop) (pairs : List (Usize × Usize)) (src into : ℕ → Vec) : ℕ → Vec :=
  pairs.foldl (init := into) fun v a => update v a.2.val (if good then src a.1.val else .none)
/-- The memory m filled from u if all is there, and else with the copies left empty. -/
def pourInto (t : Taken) (u m : Mem) : Mem :=
  { m with points := pouredOn (AllThere t u) t.wires.val u.points m.points, publics := pouredOn (AllThere t u) t.publics.val u.publics m.publics }
/-- The copies in P read as their originals in Q. -/
structure Alike (Q P : Plan) (t : Taken) : Prop where
  degree : deg P = deg Q
  wires : ∀ a ∈ t.wires.val, a.1.val < Q.nodes.val.length ∧ IsWire P a.2.val (node Q a.1.val).ring (node Q a.1.val).count.val ∧
    heldBits P a.2.val = heldBits Q a.1.val
  publics : ∀ a ∈ t.publics.val, a.1.val < Q.publics.val.length ∧ a.2.val < P.publics.val.length ∧
    ∀ d v, IsPublic (deg Q) (shown Q a.1.val) d v → IsPublic (deg P) (shown P a.2.val) d v
/-- The part of an audit takes an attempt from the memory u of party j, before its first message. A refusal stops it. -/
def Member.pour (x : Member) (t : Taken) (j : ℕ) (u : Mem) : Member.Move Unit :=
  if x.Until 0 ∧ IsAudit x.plan ∧ x.me = j then
    Member.ends (if AllThere t u then .ok () else .error .Order, { x with mem := pourInto t u x.mem })
  else (.error .Order, x.stop)
/-- The call takes this step from a closed run y on the same set-up, which is no audit, and else it refuses. -/
def Member.pourFrom (x : Member) (t : Taken) (y : Member) : Member.Move Unit :=
  if y.plan.run ∧ ¬ IsAudit y.plan ∧ y.setup = x.setup ∧ y.now = .Closed then x.pour t y.me y.mem else (.error .Order, x.stop)

end Refine.SeedEngineFirm
