import Refine.FrazilRobust.Proof.Watch.Batch
import Refine.FrazilRobust.Proof.Watch.Run
import Refine.FrazilRobust.Proof.Watch.Sums
import Refine.FrazilRobust.Proof.Watch.Single
/-! # One round -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open seed_engine.relay (Relay)
open seed_engine.firm (Fault)
open seed_engine.firm.account.sheet (Sheet)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.Frazil.Batch (at_vec at_slice passed_on)
open Watching

theorem came_eq (got : Slice (Option (alloc.vec.Vec U8))) (j : Usize) : watch.came got j = ok got.val[j.val]?.join := by
  have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) got j = ok got.val[j.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [watch.came, this, bind_tc_ok]
  rcases got.val[j.val]? with _ | _ | x <;> simp [vec_clone]
theorem gather_spec {g w} (got : Slice (Option (alloc.vec.Vec U8))) (v : Slice Usize) (hv : Lists g w v.val) :
    watch.gather got v ⦃ m late => owned m.val = (all w).map (fun j => got.val[j]?.join.elim [] (bytes ·.val)) ∧
      late.val = those (all w) fun j => got.val[j]?.join = none ⦄ := by
  have := hv.len
  unfold watch.gather watch.gather_loop
  refine over_loop (all w) _ (fun k (x : Strings × U32) => owned x.1.val = k.map (fun j => got.val[j]?.join.elim [] (bytes ·.val)) ∧
    x.2.val = those k fun j => got.val[j]?.join = none) _ _ _ (by simp; omega) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨m, late⟩ hi en ⟨hm, hl⟩
    have l : m.val.length < 2 ^ 31 := by have := congrArg List.length hm; simp [owned] at this; omega
    obtain ⟨e, -, lt⟩ := hv.at' i.val (by omega)
    simp only [watch.gather_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_slice v i (by omega), came_eq, push_eq m _ l, lift_eq, List.map_append, those_concat,
      List.map_singleton, ← hm, ← hl, ← e]
    cases got.val[v.val[i.val].val]?.join
    · exact spec_bind (bit_spec _ lt) fun b hb => (spec_ok _).2 ⟨_, rfl, by simp [toVec_val (show (m.val ++ [_]).length < _ by simp; omega), owned], by simp [hb]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [toVec_val (show (m.val ++ [_]).length < _ by simp; omega), owned], by simp⟩
  · rintro it it' ⟨m, late⟩ en h
    simp only [watch.gather_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem beside_eq (n : Next) (late : U32) : watch.beside n late = ok (besideLate late.val n) := by
  have e : ends 0 late.val = .End 0#u32 late := ends_of rfl rfl
  cases n <;> simp only [watch.beside, besideLate, nonzero rfl, ← apply_ite ok, e, lift_eq, bind_tc_ok]
  rw [ends_of (and_not ..) (UScalar.val_or ..)]
theorem beside_rule {g} {c : Result (Next × Watch)} {x : Acts Watch Next} {w} (h : Leads c (Went g) x w) (late : U32) :
    Leads (do let (n, w') ← c; let n' ← watch.beside n late; ok (n', w')) (Went g) (besideLate late.val <$> x) w := by
  refine .map (.bind fun a t e => .pure (spec_bind (h a t e) ?_))
  rintro ⟨a', w'⟩ ⟨h0, h1, h2⟩
  obtain rfl : a = a' := h0.symm
  simp only [uncurry_apply_pair, beside_eq, bind_tc_ok]
  refine (spec_ok _).2 ?_
  cases a <;> simp only [besideLate] <;> first | exact went_end h1 ⟨_, _, rfl⟩ | skip
  all_goals split; exacts [went_end h1 ⟨_, _, rfl⟩, ⟨rfl, h1, h2⟩]

variable [X : Ext] [L : Laws]
theorem misfits {aes} (E : Sound aes) {g w} (G : FirmGroup g) (K : Kept' g w) (lk : Locked w) (S : Summed g w) : Misfits g w := fun late m hm h =>
  misfit_spec E G K lk.2.2.1 late m hm fun c x hx => by
    have := ((if_neg c).mp h).2 x hx 0 (List.length_pos_iff.2 S.2.2.2.2.1)
    unfold totalsAt at this; dsimp only at this; split at this
    · rw [← bytes_length]; assumption
    · cases this
omit L in
/-- The claim on the round of Commit and (A1). -/
def Commits' (g : Group) : Prop := ∀ {w}, Kept' g w → Locked w → (w.shown.val.length = count w ∧ ∀ s ∈ w.shown.val, Sized 256 (2 ^ 17) s.val) →
  w.sums.val = [] → w.opened.val = [] → ∀ m : Slice (alloc.vec.Vec U8), m.val.length = (all w).length →
    Leads (Watch.committed w g m) (Went g) (committed g (owned m.val)) w
theorem round_spec {aes} (E : Sound aes) {g} (G : FirmGroup g) (C : Commits' g) (w R active) (got : Slice (Option (alloc.vec.Vec U8))) (F : FitWatch g w) :
    Leads (Watch.round w (g, R) active got) (Went g) (watches g R active got.val) w := by
  have K := kept_of G F
  have K' : Kept' g { w with stage := .Over } := ⟨K.row, K.source, K.audited⟩
  unfold watches Watch.round
  simp only [uncurry_apply_pair, preparers_eq, bind_tc_ok, core.mem.replace]
  refine .get (.step (all_spec K) fun v hv => .step (gather_spec got v.deref (by rwa [deref_val])) ?_)
  rintro ⟨m, late⟩ ⟨hm, hl⟩
  have lm : m.val.length = (all w).length := by simpa [owned] using congrArg List.length hm
  have lm' : m.deref.val.length = (all { w with stage := .Over }).length := by rwa [deref_val]
  have fit := F.stage
  rw [← hm, ← hl, uncurry_apply_pair, ← deref_val m]
  refine .becomes ?_
  cases S : w.stage with
  | Dead s aid asked => exact in_search_spec E.words K' R s aid asked active got
  | Keys =>
    rw [S] at fit
    exact single_spec E K' fit.2 (misfits E G K' fit.1 fit.2) m.deref lm' late
  | Batch r Y locked => rw [S] at fit; rw [deref_val]; exact beside_rule (in_batch_spec E.words K' r locked fit m lm) late
  | Run r O => rw [S] at fit; exact beside_rule (in_run_spec E G K' r fit m.deref) late
  | Passed =>
    rw [S] at fit
    exact beside_rule (C K' fit.1 ⟨fit.2.1, fit.2.2.1⟩ fit.2.2.2.1 fit.2.2.2.2 m.deref lm') late
  | Sums u =>
    rw [S] at fit
    exact beside_rule (summed_spec E G K' fit.1 fit.2 (misfits E G K' fit.1 fit.2) u m.deref lm') late
  | Over =>
    simp only [Watch.go, bind_tc_ok, uncurry_apply_pair, beside_eq]
    exact .pure ((spec_ok _).2 ⟨by simp [besideLate, show Nat.ldiff 0 late.val = 0 from bits_ext fun _ => by simp], rfl, trivial⟩)

end Refine.FrazilRobust.Proof.Watcher
