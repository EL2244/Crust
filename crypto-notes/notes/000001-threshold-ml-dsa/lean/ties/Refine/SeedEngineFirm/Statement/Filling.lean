import Refine.SeedEngineFirm.Statement.Pour
import Refine.SeedEngineFirm.Statement.Audit
/-! # The calls that fill an audit

Section 4 of specs/exact-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.firm.audit (Audit)

/-- **pour and fill** copy attempt i into the part of a party and into a mirror, and refuse with Order where something is missing. pour also
refuses a batch, an audit, another set-up and a run that is not closed, and fill refuses a shadow beside the mirror of a holder. -/
def Pours : Prop := Words64 → ∀ (X : Ext) (A : Audit) (i : Usize) t, A.taken.val[i.val]? = some t →
  (∀ r x u y, FirmOk x.plan → Acts r x → Acts u y → x.plan = A.plan → Fillable A u.store → Alike y.plan x.plan t →
    firm.audit.Audit.pour A i r u ⦃ o r' => Matches Done o (x.pourFrom t y).1 ∧ Acts r' (x.pourFrom t y).2 ⦄) ∧
  ∀ M g u h, IsMirror M g → IsMirror u h → g.plan = A.plan → A.plan.publics.val.length < cap → Fillable A u.store → Alike h.bent g.bent t →
    firm.audit.Audit.fill A i M u ⦃ o M' => o = (if g.shadow = h.shadow ∧ AllThere t h.mem then .Ok () else .Err .Order) ∧
      IsMirror M' (if g.shadow = h.shadow then { g with mem := pourInto t h.mem g.mem } else g) ⦄

end Refine.SeedEngineFirm
