import Refine.FrazilRobust.Proof.Safe.Party.Defs
import Refine.SeedEngineFirm.Statement.SheetCalls
/-! # Sheets with room, and the mirror of a run for u -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)

/-- A sheet on prover j and these terms, with room for an account. -/
def Shadow (t : Terms) (j : ℕ) (s : Sheet) : Prop := ∃ p, IsSheet s p ∧ p.terms = t ∧ p.Room 0 ∧ p.j = j
/-- All public vectors are there, and none is a list of lanes. -/
def Filled (P : Plan) (u : ℕ → Vec) : Prop := ∀ p < P.publics.val.length, (u p).There ∧ ∀ l, u p ≠ .lanes l
/-- The mirror and the record of a run for u, at a holder with its keys or at a shadow, after the rows of n provers. The replies are there if full holds. -/
def Checking [Ext] (aes : Cipher) (keys : Option Keys) (full : Prop) (n : ℕ) (R : case.Rows) : Prop :=
  ∃ s O y, RunPlan R.terms s O y.plan ∧ R.check = O.check ∧ IsMirror R.mirror y ∧ SeedEngineFirm.Serves y.plan keys ∧ y.mem.stars = [] ∧
    (full → Filled y.plan y.mem.publics) ∧ (∀ a ∈ O.rows.val, (y.mem.points a.x.val).There ∧ (y.mem.points a.key.val).There) ∧
    Waiting aes keys y.bent R.mirror ∧ R.mirror.words.val.length ≤ n * 2 ^ 13 ∧ R.record.views.val ≠ [] ∧ R.record.views.val.length ≤ 2 ^ 10 ∧
    R.record.opened.val.length < 2 ^ 16

end Refine.FrazilRobust.Proof.Sheets
