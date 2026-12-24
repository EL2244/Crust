import Refine.FrazilRobust.Proof.Safe.Party.Runs.Dead
import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Account
import Refine.SeedEngineFirm.Proof.Record
/-! # The audit, accounts and questions return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Work
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open frazil.key (Share)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch (deg node shown preparers IsWire IsShown)
open Refine.SeedEngineFirm (Member IsCrew FirmOk deadK deadF deadP deadL)
open Refine.SeedEngineFirm.Proof.Safe (Mems now_eq)
open Refine.SeedEngineFirm.Dispute (Dying IsDead HoldsAll Carries)
open Refine.RobustRuns (On)
open Refine.FrazilRobust.Proof.Parts (length_flatMap_le)
variable {α β : Type} {b t : Bench} {u : ℕ}

theorem all_of {f : α → Option β} {P : β → Prop} {l : List α} (h : ∀ a ∈ l, ∃ c, f a = some c ∧ P c) :
    ∃ y, l.mapM f = some y ∧ y.length = l.length ∧ ∀ c ∈ y, P c := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons a l ih =>
    obtain ⟨c, e, p⟩ := h a (by simp)
    obtain ⟨y, k, n, q⟩ := ih fun a m => h a (by simp [m])
    exact ⟨c :: y, by simp [e, k], by simp [n], List.forall_mem_cons.2 ⟨p, q⟩⟩
variable [X : Ext] {aes : Cipher} (O : Outside aes) (hu : u < 2 ^ 62) (Li : Live b.holder u) (F : FitBench b)
  (B : Busy aes b.holder.share b.holder.keys b.work u)
include O hu Li F
theorem totals_some (p : b.Passed) (v : Bytes) : ∃ y, b.totals aes v = some y ∧ y.length ≤ 8 ∧ ∀ c ∈ y, c.bytes.length ≤ 2 ^ 12 := by
  have st := F.stage
  rw [show b.work.stage = .Passed from p] at st
  refine (all_of (P := fun c : Totals => c.bytes.length ≤ 2 ^ 12) fun y m => ?_).imp fun _ k => ⟨k.1, by simpa [k.2.1, Bench.audited] using F.audited.2.1, k.2.2⟩
  obtain ⟨n, e, -⟩ := st.2.2 y m
  obtain ⟨w, k⟩ := Option.isSome_iff_exists.1 (Served.blend_some O.2.2.1 b.group.profile (bytes b.work.last.val) y v)
  refine ⟨_, by rw [show heldNonce b.work y = some n from e, k]; rfl, ?_⟩
  have : b.degree ≤ 8 := degree_le Li
  simp [Totals.bytes, Blend.sums, Blend.on, pack, Batch.fBytes_length, kBytes, List.length_flatMap]
  omega
include B
omit O hu F in
theorem after_self : After aes b u b := ⟨signed_self Li, B.mono (by omega), kin_of rfl rfl⟩
theorem summing_goes (v : Bytes) : Goes (summing aes v) b fun r b' => After aes b u b' ∧ Brief r := by
  have no (e) : After aes b u b ∧ Brief (.error e) := ⟨after_self Li B, fun _ c => nomatch c⟩
  refine .get (.inside .test (fun _ p => .inside .test (fun _ _ => .becomes ?_) no) no)
  obtain ⟨y, e, n, k⟩ := totals_some (aes := aes) O hu Li F p.1 v
  rw [e]
  refine .map ⟨_, bind_tc_ok .., ⟨signed_self Li, B.mono (by omega), kin_of rfl rfl⟩, ?_⟩
  rintro _ ⟨⟩
  exact (length_flatMap_le _ _ _ k).trans_lt (by omega)
theorem keying_goes (v : Bytes) : Goes (keying aes v) b fun r b' => After aes b u b' ∧ Brief r := by
  refine .get (.inside .test (fun _ _ => .becomes (.pure ⟨⟨signed_self Li, B.mono (by omega), kin_of rfl rfl⟩, ?_⟩))
    fun _ => ⟨after_self Li B, fun _ c => nomatch c⟩)
  rintro _ ⟨⟩
  have := F.audited.2.1
  have := length_flatMap_le b.audited (fun y => (siteOf b.group.profile b.work.source y).keys) 1056 fun y _ => by
    have := Served.rising_le (siteOf b.group.profile b.work.source y).members
    have := (Served.pairs_le (rising (siteOf b.group.profile b.work.source y).members)).trans (Nat.mul_le_mul this this)
    simp only [Site.keys, List.length_append, List.length_map]; omega
  refine (length_flatMap_le _ _ 32 fun _ _ => by simp [kBytes]).trans_lt ?_
  simp only [Bench.points, pointsOf, keysOf, Bench.audited, nats, List.length_map] at *
  omega
theorem takes_goes (v : Bytes) : Goes (takes v) b fun _ b' => After aes b u b' :=
  .get (.inside .test (fun _ _ => .inside .test (fun _ _ => ⟨_, rfl, signed_self Li, trivial,
    kin_trans (b' := b.taking v) ⟨rfl, fun x m => .inr (from_change (by intro; rfl) _ x m)⟩ (kin_ended _)⟩) fun _ => after_self Li B) fun _ => after_self Li B)
omit O hu Li F B in
/-- The state after a failed batch has opened, if it has. -/
def Still (aes : Cipher) (b : Bench) (u : ℕ) (t : Bench) : Prop := (t.holder = b.holder ∧ t.shelf = b.shelf ∧ t.work.source = b.work.source) ∧
  Busy aes b.holder.share b.holder.keys t.work u ∧ Recalls b.degree (some t.work) ∧ (t.Passed → t = b)
omit O hu Li in
theorem still_self : Still aes b u b := ⟨⟨rfl, rfl, rfl⟩, B, F.source.2, fun _ => rfl⟩
theorem killed_then {f : Unit → Acts Bench β} {Q} (h : ∀ t, Still aes b u t → Goes (f ()) t Q ∧ ∀ e, Q (.error e) t) : Goes (killed >>= f) b Q := by
  refine ((killed_goes O hu Li F B).mono (Q' := fun _ t => Still aes b u t) ?_).bind (fun _ t k => (h t k).1) fun e t k => (h t k).2 e
  rintro _ _ (rfl | ⟨r, own, rfl, k⟩)
  · exact still_self F B
  · exact ⟨⟨rfl, rfl, rfl⟩, k, by rintro _ ⟨⟩; simp [Batch.toVec_val (l := ([] : List (Option ahead.Nonce)))], nofun⟩
omit O hu F B in
theorem Still.after (h : Still aes b u t) : After aes b u t := ⟨by rw [h.1.1]; exact signed_self Li, h.2.1.mono (by omega), kin_of h.1.2.2 h.1.2.1⟩
omit B in
theorem caseFor_ends (h : Still aes b u t) (request : Bytes) : Ends (caseFor aes t request) fun c =>
    ∃ j, Sheets.Shadow b.holder.keys.terms j c.1.2 := by
  have W := O.1.words
  obtain ⟨⟨e1, -, e3⟩, B, -, p⟩ := h
  have hs := F.source.1
  unfold caseFor
  unfold Busy at B
  dsimp only
  split <;> rename_i e
  · obtain rfl := p e
    have few : t.audited.length ≤ 8 := by simpa [Bench.audited] using F.audited.2.1
    split
    · refine (Ends.plainly (P := fun _ => True) fun _ _ => trivial).bind fun v _ => ?_
      obtain ⟨y, k, -⟩ := totals_some (aes := aes) O hu Li F e (bytes v.val)
      exact (Ends.rich (P := fun _ => True) (by rw [k]; rfl) fun _ _ => trivial).bind fun _ _ => .map (Ends.mono
        (Served.sums_ends (valid Li) O (firm Li) (me_lt Li) hs few (by simp) _ _) fun _ k => ⟨_, .of k.2⟩)
    split
    · exact .map (Ends.mono (Served.keys_ends (valid Li) O (firm Li) (me_lt Li) hs few _) fun _ k => ⟨_, .of k.2⟩)
    · exact .plainly nofun
  · rw [e, e3] at B
    obtain ⟨x, on, eq, full⟩ := B
    obtain ⟨s, es, S⟩ := on.acts.firm.1
    have T := (SeedEngineFirm.Proof.sources_holds W).2.1 _ s es
    rw [e1, e3]
    refine Ends.test.bind fun _ _ => (Sheets.check_ends O (firm Li) (valid Li) (serves Li) hs (full := x.now = .Closed) (by simp) _ fun Q G q => ?_).bind
      fun c ⟨_, k, et⟩ => ?_
    · obtain ⟨-, rfl⟩ : _ = Q ∧ x.plan = G := by simpa using eq.symm.trans q
      refine ⟨_, _, ?_, full, fun d => on.plan ▸ T.2 _ d (on.plan ▸ SeedEngineFirm.Proof.firmMirrored_holds _ on.ok)
        (on.plan ▸ (SeedEngineFirm.Proof.records_holds W).1 _ on.ok) (on.plan ▸ shows on)⟩
      simp
    obtain ⟨z, ez, k, -⟩ := spec_imp_exists (Sheets.rows_spec O k (by norm_num) b.holder.keys.me T.1 fun c => by
      have := of_decide_eq_true c
      rw [on.acts.view.2.1, S.fixed.2.1] at this
      exact (if_neg this.1).trans this.2)
    rw [ez, thenMap, show ∀ f, (f <$> Result.ok z) = .ok (f z) from fun _ => bind_tc_ok ..]
    exact (Ends.call ((spec_ok z.1).2 k)).bind fun _ k => .pure ⟨_, et ▸ k⟩
  · rw [e, e3] at B
    rw [e3, Bench.me, e1]
    exact Ends.test.bind fun _ _ => (basic_ends O hu Li hs B request).mono fun _ k => ⟨_, .of k.2⟩
  · exact .plainly nofun
theorem accounting_goes (v : Bytes) : Goes (accounting aes v) b fun r b' => After aes b u b' ∧ Brief r := by
  have rest {t} (h : Still aes b u t) : Goes (do
      let b ← get
      let c ← inside (caseFor aes b v)
      let A := { b.work with proved := true }
      fun _ => thenMap (ownAccount aes b.holder c.1.1 c.2 c.1.2 (some A)) fun x => (x.1, { b with work := A, holder := x.2 })) t
      fun r b' => After aes b u b' ∧ Brief r := by
    refine .get (.inside (caseFor_ends O hu Li F h v) (fun c ⟨_, k⟩ => ?_) fun _ => ⟨h.after Li, fun _ c => nomatch c⟩)
    obtain ⟨x, e, s, len⟩ := Sheets.ownAccount_ends O Li hu (A := some { t.work with proved := true }) (by rintro _ ⟨⟩; exact h.2.2.1 t.work rfl) k
    rw [h.1.1]
    exact ⟨(x.1, ⟨{ t.work with proved := true }, x.2, t.shelf⟩), by show thenMap _ _ = _; rw [e]; exact bind_tc_ok .., ⟨s, h.2.1.mono (by omega), kin_of h.1.2.2 h.1.2.1⟩,
      fun a q => (len a q).trans (by norm_num)⟩
  exact .get (.inside .test (fun _ _ => ite (fun _ => killed_then O hu Li F B fun _ h => ⟨rest h, fun _ => ⟨h.after Li, fun _ c => nomatch c⟩⟩)
    fun _ => rest (still_self F B)) fun _ => ⟨after_self Li B, fun _ c => nomatch c⟩)
theorem asking_goes (v : Slice U8) : Goes (asking v) b fun r b' => After aes b u b' ∧ Brief r := by
  refine killed_then O hu Li F B fun t h =>
    ⟨.get (.inside .test (fun _ _ => ?_) fun _ => ⟨h.after Li, fun _ c => nomatch c⟩), fun _ => ⟨h.after Li, fun _ c => nomatch c⟩⟩
  split
  swap; · exact .throw ⟨h.after Li, fun _ c => nomatch c⟩
  rename_i e
  obtain ⟨⟨e1, e2, e3⟩, B, -⟩ := h
  unfold Busy at B
  rw [e] at B
  obtain ⟨z, ez, k1, k2, k3⟩ := spec_imp_exists (claim_spec O hu Li B t.group.kid v)
  rw [e1]
  refine ⟨_, (congrArg (thenMap · _) ez).trans (bind_tc_ok ..), ⟨⟨rfl, k1⟩, k2, kin_of e3 e2⟩, fun a q => ?_⟩
  obtain ⟨o, _⟩ := z
  cases o <;> cases q
  simpa using k3 _ rfl

end Refine.FrazilRobust.Proof.Work
