import Refine.SeedEngine.Statement.Serving
import Refine.SeedEngine.Statement.Spread
import Rust.SeedEngineProgram.Funs
/-! # Two tests on all keys and programs

Section 1 of specs/moulin-on-coverings.md. The claims ask nothing of keys, plans or programs, and speak of calls that pass. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The keys have the terms of the plan, lie on a family just if the plan is marked as covered, name no signers, and are sealed as the plan asks. -/
def Served (P : Plan) (k : keys.Keys) : Prop := P.terms = k.terms ∧ (P.covered = true ↔ k.tag.digest.val ≠ []) ∧ k.tag.signers.val = 0 ∧
  GuardedAs P k
/-- **start, open and outside pass only on keys that the plan serves,** and start and open on no firm plan. -/
def OnlyServed : Prop := ∀ [seed_engine.Ext] (k : keys.Keys) (P : Plan),
  (∀ s q held x, run.Run.start k s q held P = ok (.Ok x) → Served P k ∧ P.firm = none) ∧
  (∀ id names x, run.after.Run.open k id names P = ok (.Ok x) → Served P k ∧ P.firm = none) ∧
  ∀ id x, draw.outside k P id = ok x → Served P k
/-- **Outside firm programs, finish passes folds on slots only with no link and not after follow, and parts only without follow.** -/
def FitsSlots : Prop := ∀ c : Program, spread.Program.fit_slots c = ok (Spread.fitSlots c) ∧ ∀ P, Program.finish c = ok (.Ok P) →
  (1 < c.plan.terms.slots.val ∧ c.plan.parties.folds ∧ c.plan.firm = none → c.plan.ties.val = [] ∧ c.follows = false) ∧ ¬ (c.hides ∧ c.follows)

end Refine.SeedEngine.Batch
