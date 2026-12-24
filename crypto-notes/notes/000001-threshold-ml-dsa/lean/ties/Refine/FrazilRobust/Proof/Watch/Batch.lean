import Refine.FrazilRobust.Proof.Watch.Search
import Refine.FrazilRobust.Proof.Ahead.Hold
/-! # A round of the batch -/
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

theorem picked_next {α : Type} (l : List (ℕ × α)) {i} (h : i < l.length) (p : ℕ × α → Bool) :
    setOf (((l.take (i + 1)).filter p).map (·.1)) = setOf (((l.take i).filter p).map (·.1)) ||| if p l[i] then 2 ^ l[i].1 else 0 := by
  rw [take_step l h, List.filter_append, List.map_append, setOf_append]
  by_cases c : p l[i] <;> simp [c, setOf]
theorem views_len (r : Relay) : r.desk.views.deref.len.val = r.desk.views.val.length := by simp
theorem cut_root_spec (m : alloc.vec.Vec U8) (root : Usize) (h : root.val = 64 ∨ root.val = 0) (hm : m.val.length = 32 + root.val) :
    watch.cut_root m root ⦃ d m' => d = digestOf (if root.val = 64 then (bytes m.val).drop 32 else zeros 64) ∧ bytes m'.val = (bytes m.val).take 32 ⦄ := by
  unfold watch.cut_root
  refine spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by scalar_tac)) ?_
  rintro ⟨s, back⟩ ⟨-, ls, hb⟩
  simp only [uncurry_apply_pair, alloc.vec.Vec.split_off, if_pos (show (32#usize).val ≤ m.val.length by simp; omega), bind_tc_ok]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [Slice.part, alloc.vec.Vec.deref, alloc.vec.Vec.val] at *; omega)) fun u hu => (spec_ok _).2 ⟨?_, ?_⟩
  · refine (digestOf_of ?_).symm
    have eu : u.val = m.val.drop 32 := by rw [hu]; simp [Slice.part, alloc.vec.Vec.deref, alloc.vec.Vec.val, List.take_of_length_le]
    rw [hb, eu]
    obtain c | c := h
    · simp [c, List.setSlice!, hm, bytes_drop, List.take_of_length_le]
    · simp [c, List.setSlice!, hm, zeros, bytes]; rfl
  · simp [Slice.part, alloc.vec.Vec.val, bytes_take]
theorem replied_rule {γ} (r : core.result.Result Strings Fault) (bad : U32) {k : core.result.Result Strings Next → Result γ} {Q}
    (h : k (match r with
      | .Err (.Named U) => .Err (ends (U.val ||| bad.val) 0)
      | .Err f => .Err (if bad.val ≠ 0 then ends bad.val 0 else endOf f)
      | .Ok x => if bad.val ≠ 0 then .Err (ends bad.val 0) else .Ok x) ⦃ Q ⦄) : (watch.replied r bad >>= k) ⦃ Q ⦄ := by
  have e : ends bad.val 0 = .End bad 0#u32 := ends_of rfl rfl
  rcases r with x | U | U | _ <;> simp only [watch.replied, lift_eq, bind_tc_ok, nonzero rfl, ended_eq, ← apply_ite ok, ← apply_ite core.result.Result.Err, ← e]
  exacts [h, ends_of (UScalar.val_or U bad) (show (0#u32).val = 0 from rfl) ▸ h, h, h]

variable [X : Ext] [L : Laws]
omit X L in
theorem rooted_spec {g w} (K : Kept' g w) (none : w.roots.val = []) (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) :
    let len := if 0 < count w then 96 else 32; let whole := (owned m.val).map fun x => if x.length = len then x else zeros len
    Watch.rooted w m ⦃ bad w' m' => bad.val = setOf ((((all w).zip (owned m.val)).filter (·.2.length ≠ len)).map (·.1)) ∧
      w' = { w with roots := vec (whole.map fun x => digestOf (if 0 < count w then x.drop 32 else zeros 64)) } ∧ owned m'.val = whole.map (·.take 32) ⦄ := by
  intro len whole
  unfold Watch.rooted Watch.rooted_loop
  simp only [preparers_eq, bind_tc_ok, lift_eq]
  refine spec_bind (all_spec K) fun v hv => spec_bind (Usize.mul_spec (by have := usize_big; have := Bool.toNat_le (decide (w.source.order.attempts > 0#usize)); rw [bool_val]; simp only [show (64#usize).val = 64 from rfl]; omega)) fun root hr => ?_
  have hr : root.val = if 0 < count w then 64 else 0 := by rw [hr, bool_val]; split <;> simp_all [count]
  have hl : len = 32 + root.val := by rw [hr]; unfold len; split <;> rfl
  have := hv.len
  have : root.val ≤ 64 := by rw [hr]; split <;> omega
  have lw : whole.length = m.val.length := by simp [whole, owned]
  refine spec_bind (write_loop _ (fun x : alloc.vec.Vec Digest × Slice (alloc.vec.Vec U8) × U32 => x.2.1.val)
    (fun k x => x.1.val = (whole.take k).map (fun x => digestOf (if 0 < count w then x.drop 32 else zeros 64)) ∧
      x.2.2.val = setOf (((((all w).zip (owned m.val)).take k).filter (·.2.length ≠ len)).map (·.1)))
    (fun j u => bytes u.val = whole[j]!.take 32) (fun x => x.2.2.val = setOf ((((all w).zip (owned m.val)).filter (·.2.length ≠ len)).map (·.1)) ∧
      x.1 = vec (whole.map fun x => digestOf (if 0 < count w then x.drop 32 else zeros 64)) ∧ owned x.2.1.val = whole.map (·.take 32)) _ _ (by simp; omega)
    ⟨none, rfl⟩ ?_ ?_) fun ⟨_, _, _⟩ h => (spec_ok _).2 ⟨h.1, by rw [← h.2.1], h.2.2⟩
  · rintro i it it' ⟨r, u, bad⟩ hi en ⟨hr', hb⟩ lu at'
    have hi : i.val < v.val.length := by simpa using hi
    dsimp only at hr' hb lu at'
    rw [getElem!_pos u.val _ (by omega), getElem!_pos m.val _ (by omega)] at at'
    have lr : r.val.length < 2 ^ 31 := by rw [hr']; simp; omega
    have wi : whole[i.val] = if m.val[i.val].val.length = len then bytes m.val[i.val].val else zeros len := by simp [whole, owned]
    have cut (x : alloc.vec.Vec U8) (hx : bytes x.val = whole[i.val]) (s : Slice (alloc.vec.Vec U8)) (hs : s.val = u.val.set i.val x) (b : U32)
        (hb : b.val = setOf (((((all w).zip (owned m.val)).take (i.val + 1)).filter (·.2.length ≠ len)).map (·.1))) : (do
        let (y, back) ← Slice.index_mut_usize s i
        let (a, z) ← watch.cut_root y root
        let r' ← r.push a
        ok (ControlFlow.cont (it', r', back z, b))) ⦃ (y : ControlFlow _ (alloc.vec.Vec Digest × Slice (alloc.vec.Vec U8) × U32)) => ∃ x' z, y = .cont (it', x') ∧
          (x'.1.val = (whole.take (i.val + 1)).map (fun x => digestOf (if 0 < count w then x.drop 32 else zeros 64)) ∧
          x'.2.2.val = setOf (((((all w).zip (owned m.val)).take (i.val + 1)).filter (·.2.length ≠ len)).map (·.1))) ∧
          x'.2.1.val = u.val.set i.val z ∧ bytes z.val = whole[i.val]!.take 32 ⦄ := by
      refine spec_bind (Slice.index_mut_usize_spec s i (by simp [hs]; omega)) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      rw [show s.val[i.val]'(by simp [hs]; omega) = x by simp [hs], uncurry_apply_pair]
      refine spec_bind (cut_root_spec x root (by rw [hr]; split <;> simp) (by rw [← bytes_length, hx, wi, ← hl]; split <;> simp [zeros, *])) ?_
      rintro ⟨_, z⟩ ⟨rfl, hz⟩
      simp only [uncurry_apply_pair, push_eq r _ lr, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, z, rfl, ⟨?_, hb⟩, by simp [hs], by rw [hz, hx, getElem!_pos]⟩
      rw [toVec_val (by simp; omega), hr', take_step _ (show i.val < whole.length by omega), List.map_append, List.map_singleton, hx, hr]
      split <;> simp
    have more := picked_next ((all w).zip (owned m.val)) (i := i.val) (by simp [owned]; omega) (·.2.length ≠ len)
    rw [← hb, List.getElem_zip, ← (hv.at' _ hi).1] at more
    simp only [owned, List.getElem_map, bytes_length, decide_eq_true_eq] at more
    simp only [Watch.rooted_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_slice u i (by omega), at', at_vec v i hi, lift_eq]
    refine spec_bind (Usize.add_spec (by have := usize_big; simp; omega)) fun n hn => ?_
    split
    · have c : m.val[i.val].val.length ≠ len := by scalar_tac
      step as ⟨n', hn'⟩
      step as ⟨z, hz, _⟩
      refine spec_bind (Slice.index_mut_usize_spec u i (by simp; omega)) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      refine spec_bind (Slice.update_spec _ i z (by simp; omega)) fun s hs => spec_bind (bit_spec _ (hv.at' _ hi).2.2) fun f hf => ?_
      exact spec_mono (cut z (by rw [wi, if_neg c, hz, hn', hl]; simp [zeros, bytes]; rfl) s (by simp [hs]) (bad ||| f)
        (by rw [UScalar.val_or, hf, owned, more, if_pos c])) fun _ ⟨x, y, a, b, d⟩ => ⟨x, y, a, b.1, b.2, d⟩
    · have c : m.val[i.val].val.length = len := by scalar_tac
      exact cut _ (by rw [wi, if_pos c]) u (by rw [← at']; simp) _ (by rw [owned, more, if_neg (· c), Nat.or_zero])
  · rintro it it' ⟨r, u, bad⟩ en ⟨hr', hb⟩ lu p
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr' hb lu p
    rw [List.take_of_length_le (by simp [owned]; omega)] at hb
    rw [List.take_of_length_le (by omega)] at hr'
    simp only [Watch.rooted_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hb, toVec_of hr', List.ext_getElem (by simp [owned]; omega) fun j h1 h2 => ?_⟩
    have := p j (by simp at h2; omega)
    rw [getElem!_pos u.val j (by simpa [owned] using h1), getElem!_pos whole j (by simpa using h2)] at this
    simpa [owned] using this

theorem keep_spec (W : Words64) {g w} (K : Kept' g w) (e1 : w.described.val = []) (e2 : w.kits.val = []) (r : Relay) {Y} (S : Shaped w.source Y)
    (D : Replied w.source Y r.publics.val.length (heardIn r.publics)) (T : ∀ y < w.source.order.kits.val, (toldOf (heardIn r.publics) w.source Y y).1 < 2 ^ 22) :
    Watch.keep w r Y ⦃ w' => w' = { w with
        digest := r.g, described := strings ((List.range (count w)).map (description (heardIn r.publics) w.source Y))
        kits := vec ((List.range w.source.order.kits.val).map fun y => let t := toldOf (heardIn r.publics) w.source Y y; ⟨⟨.ofNat 32 t.1⟩, ⟨.ofNat 128 t.2⟩⟩) } ∧
      w'.described.val.length = count w ∧ (∀ d ∈ w'.described.val, d.val.length = 30752) ∧ w'.kits.val.length = w.source.order.kits.val ∧
      ∀ k ∈ w'.kits.val, k.shown.val < 2 ^ 22 ⦄ := by
  have := K.count; have : w.source.order.kits.val ≤ 512 := K.source.body.1.2.1
  have read (y) := (L.describes W _ _ r _ _ g _ (L.hearing.2 r) K.row.robust K.source y).1 Y S
  unfold Watch.keep Watch.keep_loop0 Watch.keep_loop1
  simp only [Relay.digest, bind_tc_ok]
  refine spec_bind (push_loop _ (fun y x => bytes x.val = description (heardIn r.publics) w.source Y y ∧ x.val.length = 30752) _ _ e1 (by omega)
    (fun i it it' u hi en => ⟨_, by simp only [Watch.keep_loop0.body, en, bind_tc_ok, uncurry_apply_pair, bind_assoc], ((read i).1 hi).2 D⟩)
    fun it it' u en => by simp only [Watch.keep_loop0.body, en, bind_tc_ok, uncurry_apply_pair]) fun a ha => ?_
  refine spec_bind (push_loop _ (fun y x => toldIn x = toldOf (heardIn r.publics) w.source Y y ∧ x.shown.val < 2 ^ 22) _ _ e2 (by omega)
    (fun i it it' u hi en => ⟨_, by simp only [Watch.keep_loop1.body, en, bind_tc_ok, uncurry_apply_pair, bind_assoc],
      spec_mono ((read i).2.1 hi D) fun x hx => ⟨hx, by have := T _ hi; rwa [← hx] at this⟩⟩)
    fun it it' u en => by simp only [Watch.keep_loop1.body, en, bind_tc_ok, uncurry_apply_pair]) fun b hb => (spec_ok _).2 ⟨?_, by simpa [count] using ha.length_eq.symm,
      each_of (ha.imp fun _ _ h => h.2), by simpa using hb.length_eq.symm, each_of (hb.imp fun _ _ h => h.2)⟩
  rw [count, strings_of (v := a) (map_of (ha.imp fun _ _ h => h.1)), ← toVec_of (v := b) (l := (List.range w.source.order.kits.val).map fun y =>
    let t := toldOf (heardIn r.publics) w.source Y y; ⟨⟨.ofNat 32 t.1⟩, ⟨.ofNat 128 t.2⟩⟩) ((List.map_id _).symm.trans (map_of (g := id) (hb.imp fun _ _ h => (told_of h.1).symm)))]

theorem in_batch_spec (W : Words64) {g w} (K : Kept' g w) (r : Relay) {Y} (locked : Bool) (F : Shaped w.source Y ∧ w.roots.val = [] ∧ w.described.val = [] ∧
    w.kits.val = [] ∧ w.shown.val = [] ∧ w.sums.val = [] ∧ w.opened.val = []) (m : Strings) (hm : m.val.length = (all w).length) :
    Leads (Watch.in_batch w g (r, Y, locked) m) (Went g) (inBatch' g r Y locked (owned m.val)) w := by
  obtain ⟨S, e0, e1, e2, e3⟩ := F
  unfold inBatch' Watch.in_batch
  refine .get ?_
  extract_lets s len bad whole w' 
  refine .step (P := fun y : Watch × Strings × U32 => y.1 = w' ∧ y.2.1 = strings (if locked then whole.map (·.take 32) else owned m.val) ∧ y.2.2.val = bad) ?_ ?_
  · cases locked
    · exact (spec_ok _).2 ⟨rfl, (strings_of rfl).symm, rfl⟩
    · simp only [if_true, lift_eq, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      exact spec_bind (rooted_spec K e0 m.slice hm) fun ⟨_, _, _⟩ h => (spec_ok _).2 ⟨h.2.1, (strings_of h.2.2).symm, h.1⟩
  rintro ⟨_, _, b⟩ ⟨rfl, rfl, hb⟩
  have src : w'.source = w.source ∧ w'.digest = w.digest := by unfold w'; split <;> exact ⟨rfl, rfl⟩
  have K' : Kept' g w' := by unfold w'; split <;> exact ⟨K.row, K.source, K.audited⟩
  refine .ask fun ⟨x, r'⟩ e => ?_
  simp only [uncurry_apply_pair, show alloc.vec.Vec.deref (strings _) = sliceOf _ from rfl, e, bind_tc_ok]
  intro a t u
  refine replied_rule x b ?_
  rw [show b.val = bad from hb]
  revert a t
  show Leads _ (Went g) _ w
  have stop (x : Next) (h : ∃ a b, x = .End a b) : (ok (x, w') : Result _) ⦃ y => Went g y x w ⦄ := (spec_ok _).2 (went_end (by rw [src.1, src.2]) h)
  rcases x with replies | U | U | _
  rotate_left
  · exact .pure (stop _ ⟨_, _, rfl⟩)
  · exact .pure (stop _ (by split; exacts [⟨_, _, rfl⟩, endOf_end _]))
  · exact .pure (stop _ (by split; exacts [⟨_, _, rfl⟩, endOf_end _]))
  by_cases c : bad ≠ 0
  · simp only [if_pos c]; exact .pure (stop _ ⟨_, _, rfl⟩)
  simp only [if_neg c, passed_eq, same_eq, views_eq, bind_tc_ok, decide_eq_true_eq, send_eq, kinds]
  refine .ask fun _ e => ?_
  cases ok_inj e
  by_cases d : r'.desk.passed = some false
  · rw [if_pos d, if_pos d]
    refine .demand fun h => .ask fun ⟨z, next⟩ e => .becomes ?_
    simp only [Watch.dead, Watch.aid, views_eq, uncurry_apply_pair, bind_tc_ok, e, lift_eq, one_vec, kinds]
    refine .step (P := (· = if r'.desk.views.val.length = 1 then ⟨0#usize, vec []⟩ else epsilon (IsAid (heardIn r'.publics) s Y))) ?_ (by rintro _ rfl; exact search_spec W K' _ _ _ _ _)
    have := views_len r'
    split
    · rw [if_pos (by scalar_tac)]; simp [dead.Aid.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, toVec_nil]; rfl
    · have n : r'.desk.views.val.length ≠ 1 := by scalar_tac
      rw [if_neg n, src.1]
      exact spec_mono (((L.describes W _ _ r' _ _ g _ (L.hearing.2 r') K.row.robust K.source 0#usize).1 Y S).2.2 (h.resolve_left n)) fun _ h => (aid_of h).symm
  rw [if_neg d, if_neg d]
  cases locked
  · simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true]
    refine .becomes (.pure (spec_bind (Pₘ := (· = decide (r'.desk.passed = some true ∧ 1 < r'.desk.views.val.length))) (by split <;> simp [*]) ?_))
    rintro _ rfl
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, S, e0, e1, e2, e3⟩
  simp only [if_true, not_true, if_false]
  refine .demand fun ⟨D, T⟩ => .step (keep_spec W K' e1 e2 r' S D T) ?_
  rintro _ ⟨rfl, fit⟩
  have roots : w'.roots.val.length = (all w).length := by
    have := rising_le (crew w.source)
    simp only [w', if_true]; rw [toVec_val (by simp [whole, owned, hm, all]; omega)]; simp [whole, owned, hm]
  unfold Watch.open
  by_cases n : count w' = 0
  · rw [if_pos n, if_neg (by unfold count at n; scalar_tac), bind_tc_ok]
    exact .value (.becomes (.pure ((spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, ⟨roots, fit⟩, (congrArg List.length e3.1).trans n.symm, fun _ h => absurd (e3.1 ▸ (show _ ∈ w.shown.val from h)) List.not_mem_nil, e3.2⟩)))
  rw [if_neg n, if_pos (by unfold count at n; scalar_tac)]
  refine .ask fun y e => ?_
  rcases y with ⟨O, G⟩ | _
  swap; · exact fun _ _ u => by obtain ⟨_, _, -, ⟨⟩⟩ | ⟨_, _, u, -⟩ := acts_ok u; obtain ⟨_, u, -⟩ := inside_ok u; obtain ⟨_, ⟨⟩, -⟩ := rich_ok u
  have e : Opening.new w.terms w.source = _ := e
  simp only [w', if_true, e, bind_tc_ok, uncurry_apply_pair, bind_assoc, map_eq_pure_bind]
  refine .step ((L.programs W _ w.terms _ K.row.robust K.source).2.2.2.2 r'.g) fun nm en => .ask fun z ez => .value (.becomes (.pure ?_))
  rw [digestOf_of en] at ez
  rw [ez, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, ⟨roots, fit⟩, (L.programs W _ w.terms _ K.row.robust K.source).2.2.2.1 O G e, e3⟩

end Refine.FrazilRobust.Proof.Watcher
