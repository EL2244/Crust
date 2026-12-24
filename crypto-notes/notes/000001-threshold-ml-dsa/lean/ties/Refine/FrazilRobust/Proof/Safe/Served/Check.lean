import Refine.FrazilRobust.Proof.Safe.Served.Live
import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Rows
import Refine.SeedEngineFirm.Proof.Record
import Refine.SeedEngineFirm.Proof.Mirror
/-! # The rows of a check that has failed -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
variable [X : Ext] {aes : Cipher} {j n : ℕ} {R : case.Rows} (O : Outside aes)
theorem checking (h : Sheets.Checking aes none True n R) : Checking n R := fun _ =>
  let ⟨s, Q, y, a, b, c, d, e, f, g, k, l⟩ := h; ⟨s, Q, y, a, b, c, d, e, f, g, ⟨k.1, fun _ _ _ _ => nofun⟩, l⟩
include O
theorem rows_spec (h : Checking n R) (hn : n < 2 ^ 10) (hj : j < 32) (r : Relay) :
    rowsSheet seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent R (word j) none r ⦃ x =>
      (∀ s, x.1 = .Ok s → Shadowed R.terms j s) ∧ Checking (n + 1) x.2 ⦄ :=
  spec_mono (Sheets.rows_spec O (h aes) hn (word j) ((SeedEngineFirm.Proof.sources_holds O.1.words).2.2 r).1 fun _ => trivial) fun _ k =>
    ⟨fun s e => let ⟨p, a, b, c, d⟩ := k.1 s e; ⟨p, a, c, d.trans (word_val (by omega)), b⟩, checking k.2.1⟩
/-- The case on the check of a run whose replies are all in. -/
theorem check_ends {g t s Q r x} (hg : FirmGroup g) (ht : Valid t) (hs : Frazil.Serves t g.profile) (hu : IsSource g s)
    (e : Opening.new t s = .ok (.Ok (Q, r.plan))) (h : FirmOk r.plan) (K : SeedEngineFirm.Keeps r.plan r x) (F : Sheets.Filled r.plan x.publics)
    {last : Bytes} (hl : last.length = 64) (texts) : Ends (checkShadow seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent t s last texts r)
      fun c => c.1.length < 2 ^ 20 ∧ Checking 0 c.2 := by
  refine Ends.mono (Sheets.check_ends O hg ht hs hu (full := True) hl texts fun Q G q => ?_) fun c k => ⟨k.1, checking k.2.1⟩
  obtain ⟨-, rfl⟩ : Q = _ ∧ G = r.plan := by simpa using q.symm.trans e
  exact ⟨_, x.publics, by simp, fun _ => F, fun d => ((SeedEngineFirm.Proof.sources_holds O.1.words).2.2 r).2 _ d
    (SeedEngineFirm.Proof.firmMirrored_holds _ h) ((SeedEngineFirm.Proof.records_holds O.1.words).1 _ h) K.engine.publics⟩

end Refine.FrazilRobust.Proof.Served
