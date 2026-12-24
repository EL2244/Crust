import Refine.FrazilRobust.Proof.Watch.New
/-! # A round of the run for u -/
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

theorem in_a_row_spec (parts : Slice (alloc.vec.Vec U8)) (h : ∀ d ∈ parts.val, d.val.length = 30752) (l : parts.val.length ≤ 128) :
    watch.in_a_row parts ⦃ v => bytes v.val = (owned parts.val).flatten ⦄ := by
  have := usize_big
  unfold watch.in_a_row watch.in_a_row_loop
  refine over_loop parts.val _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (owned k).flatten ∧ v.val.length = 30752 * k.length) _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro i it it' v hi en ⟨hv, lv⟩
    have := h _ (List.getElem_mem hi)
    simp only [watch.in_a_row_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_slice parts i hi]
    refine spec_bind (extend_spec v _ (by simp at lv ⊢; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simp only [hu, bytes_append, hv, owned, List.map_append, List.flatten_append, deref_val]; simp
    · simp only [hu, List.length_append, lv, deref_val, List.length_singleton]; omega
  · rintro it it' v en ⟨hv, -⟩
    simp only [watch.in_a_row_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

variable [X : Ext] [L : Laws]
theorem in_run_spec {aes} (E : Sound aes) {g w} (G : FirmGroup g) (K : Kept' g w) (r : Relay) {O} (F : Locked w ∧ O.rows.val.length = min w.source.slots.val (count w) ∧
    w.shown.val = [] ∧ w.sums.val = [] ∧ w.opened.val = []) (m : Slice (alloc.vec.Vec U8)) :
    Leads (Watch.in_run w (r, O) m) (Went g) (inRun' r O (owned m.val)) w := by
  have W := E.words
  unfold inRun' Watch.in_run watch.run_round
  refine .get (.rich fun u ev => .becomes (.step (P := (· = r.desk.views.deref)) ((spec_ok _).2 rfl) ?_))
  rintro _ rfl
  refine .step (drawn_spec W K r ev) ?_
  rintro v ⟨rfl, K', a, ea⟩
  replace F : Locked v ∧ O.rows.val.length = min v.source.slots.val (count v) ∧ v.shown.val = [] ∧ v.sums.val = [] ∧ v.opened.val = [] := ea ▸ F
  clear ea a ev K w
  rename' v => w, K' => K
  have := K.count
  refine (.step ((((L.sets W).2 _ K.count).2.2.1 w.audited.deref).2 (by simpa using K.below)) fun set hs => .ask fun ⟨x, r'⟩ e => ?_)
  rw [deref_val] at hs
  rw [strings_of (v := vec m.val) (by rw [toVec_le m.property]), sliceOf_vec, show bytesOf (setBytes (count w) (audited w)) = set from bytesOf_of hs] at e
  have e : (if r.desk.views.deref.len < 2#usize then seed_engine.relay.firm.Relay.round_with r m set.deref else seed_engine.relay.firm.Relay.round_firm r m) = ok (x, r') :=
    (if_congr (by simp) rfl rfl).trans e
  simp only [uncurry_apply_pair, views_eq, bind_tc_ok, e]
  rcases x with replies | f
  swap; · simp only [ended_eq, bind_tc_ok]; exact .pure ((spec_ok _).2 (went_end rfl (endOf_end f)))
  simp only [passed_eq, same_eq, bind_tc_ok, decide_eq_true_eq, send_eq, kinds]
  refine .ask fun _ e => ?_
  cases ok_inj e
  by_cases d : r'.desk.passed = some false
  · rw [if_pos d, if_pos d]
    refine .ending fun z ez => ?_
    simp only [Watch.failed, preparers_eq, bind_tc_ok, lift_eq, one_vec, Inquiry.new, kinds]
    refine .step (in_a_row_spec _ (by simpa using F.1.2.2.1) (by simp [F.1.2.1, count]; omega)) fun texts ht => ?_
    rw [deref_val] at ht
    refine .step (((L.early aes E g w.terms 0#usize w.source w.digest texts.deref G K.row.valid K.row.serves K.source).2.2 _ _ r').1 z (by rwa [deref_val, ht])) fun y hy => ?_
    rcases z with err | c
    · rw [matches_err' hy]; exact .pure ((spec_ok _).2 ⟨ends_none.symm, rfl, trivial⟩)
    · obtain ⟨⟨u, rows⟩, rfl, rfl⟩ := matches_ok' hy
      exact .pure ((spec_ok _).2 ⟨by simp only [← ht, bytesOf_bytes, toVec_nil, one_byte case.CHECK 5 (by simp [case.CHECK]; rfl)], rfl, trivial⟩)
  rw [if_neg d, if_neg d]
  by_cases c : r'.desk.passed = some true
  swap; · rw [if_neg c, if_neg c, bind_tc_ok]; exact .becomes (.pure ((spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, F⟩))
  rw [if_pos c, if_pos c]
  refine .demand fun ⟨some', D⟩ => .becomes (.pure ?_)
  have pos := List.length_pos_iff.2 some'
  have N := counts_of W K.row.robust K.source
  unfold Watch.keep_run Watch.keep_run_loop
  simp only [views_eq, bind_tc_ok, bind_assoc]
  refine spec_bind (push_loop _ (fun y x => nats x.val = openedU (heardIn r'.publics) w.source O y ∧ Sized 256 (2 ^ 17) x.val) _ _ F.2.2.1 (by omega)
    (fun i it it' u hi en => ⟨_, by simp only [Watch.keep_run_loop.body, en, bind_tc_ok, uncurry_apply_pair, bind_assoc]; rfl, ?_⟩)
    fun it it' u en => by simp only [Watch.keep_run_loop.body, en, bind_tc_ok, uncurry_apply_pair]) fun a ha => ?_
  · have k : slotOf w.source i.val < O.rows.val.length := F.2.1 ▸ lt_min (Nat.mod_lt _ N.slots.1) ((Nat.mod_le ..).trans_lt hi)
    have z := D (_, _) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem k))
    exact spec_mono ((L.describes W _ _ r' _ _ g _ (L.hearing.2 r') K.row.robust K.source i).2 O hi ⟨_, List.getElem?_eq_getElem k, z.1, z.2.1⟩) fun x hx =>
      ⟨hx, sized_of (hx ▸ opened_bounded N F.2.1 D hi)⟩
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun i hi => ?_
  have hi : i.val = r'.desk.views.val.length - 1 := by simpa using hi.1
  rw [at_slice _ i (by simp; omega), bind_tc_ok, ← toVec_of (v := a) (l := (List.range (count w)).map fun y => numbers32 (openedU (heardIn r'.publics) w.source O y))
    ((List.map_id _).symm.trans (map_of (g := id) (ha.imp fun _ _ h => (numbers32_of h.1).symm))),
    show r'.desk.views.val.getLast! = r'.desk.views.deref.val[i.val]'(by simp; omega) by simp [hi, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, pos]]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, F.1, by simpa [count] using ha.length_eq.symm, each_of (ha.imp fun _ _ h => h.2), F.2.2.2⟩

end Refine.FrazilRobust.Proof.Watcher
