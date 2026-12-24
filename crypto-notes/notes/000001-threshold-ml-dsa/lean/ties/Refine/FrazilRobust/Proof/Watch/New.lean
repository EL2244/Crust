import Refine.FrazilRobust.Proof.Watch.Base
import Refine.FrazilRobust.Proof.Items.Source
import Refine.Maps.Ordered
import Refine.SeedEngine.Proof.Name
import Refine.Mldsa.Proof.Keccak
/-! # The request and the audited set -/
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

/-- The attempts that the first n bytes choose. -/
def chosen (t : Tape) (count n : ℕ) : List ℕ := (((List.range n).map fun i => (t i).val % 2 ^ Nat.clog 2 count).filter (· < count)).eraseDups
theorem chosen_succ (t : Tape) (count n : ℕ) : let x := (t n).val % 2 ^ Nat.clog 2 count
    chosen t count (n + 1) = chosen t count n ++ if x < count ∧ x ∉ chosen t count n then [x] else [] := by
  intro x
  rw [chosen, List.range_succ, List.map_append, List.filter_append, List.eraseDups_append, chosen]
  simp only [List.mem_eraseDups]
  generalize List.filter _ (List.map _ (List.range n)) = l
  congr 1
  by_cases c : x < count
  · rw [List.map_singleton, List.filter_cons_of_pos (by simpa using c), List.filter_nil, List.removeAll]
    split_ifs with d
    · rw [List.filter_cons_of_pos (by simpa using d.2)]; simp [List.eraseDups_cons, x]
    · rw [List.filter_cons_of_neg (by simpa [c] using fun e => d ⟨c, e⟩)]; rfl
  · rw [List.map_singleton, List.filter_cons_of_neg (by simpa using c), if_neg (c ·.1)]; rfl
theorem chosen_nodup (t : Tape) (count n : ℕ) : (chosen t count n).Nodup := by
  induction n with
  | zero => simp [chosen]
  | succ n ih =>
    rw [chosen_succ]; split_ifs with c
    · exact List.nodup_append.2 ⟨ih, by simp, fun a ha b hb e => c.2 (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
    · simpa using ih
theorem chosen_prefix (t : Tape) (count : ℕ) {k n : ℕ} (h : k ≤ n) : chosen t count k <+: chosen t count n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (chosen_succ t count _ ▸ List.prefix_append ..)
theorem power_eq : ∀ c ≤ 128, (if c ≤ 1 then 1 else 2 ^ ((c - 1).log2 + 1)) = 2 ^ Nat.clog 2 c ∧ Nat.clog 2 c ≤ 7 := by decide +kernel

variable [X : Ext] [L : Laws]
theorem choose_spec (W : Words64) (k : Array U8 32#usize) (rid : Digest) (count size : Usize) (hc : count.val ≤ 128) (hs : size.val ≤ 8) {K}
    (h : audit' (prf (bytes k.val) "frazil-robust/audited" (bytes rid.val)) count.val size.val = some K) :
    watch.choose k rid count size ⦃ v => nats v.val = K ∧ K.Pairwise (· < ·) ∧ K.length = size.val ∧ ∀ y ∈ K, y < count.val ⦄ := by
  generalize et : prf _ _ _ = t at h
  obtain ⟨n, hn, rfl⟩ : ∃ n, (chosen t count.val n).length = size.val ∧ K = (chosen t count.val n).mergeSort (· ≤ ·) := by
    unfold audit' at h
    dsimp only at h
    split at h
    · rename_i c; exact ⟨_, c.choose_spec, (Option.some.inj h).symm⟩
    · cases h
  obtain ⟨pw, lg⟩ := power_eq _ hc
  have := Nat.pow_le_pow_right two_pos lg
  have := usize_big
  unfold watch.choose watch.choose_loop
  simp only [lift_eq, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.prf_spec k _ _ (by unfold Label; decide +kernel)) fun s hs => ?_
  rw [show joined _ = bytes rid.val by simp [joined, parts], et] at hs
  let At (x : mldsa.keccak.Stream × alloc.vec.Vec Usize) (j : ℕ) := Mldsa.Gives x.1 t j ∧ nats x.2.val = chosen t count.val j
  refine spec_bind (loop.spec_decr_nat (fun x => n - Nat.findGreatest (At x) n) (fun x => ∃ j ≤ n, At x j) (fun v => nats v.val = chosen t count.val n) _ _ ?_
    ⟨0, by omega, hs, rfl⟩) fun v hv => ?_
  · rintro ⟨s, v⟩ ⟨j, hj, h⟩
    obtain ⟨hs, hv⟩ := Nat.findGreatest_spec hj h
    have le := Nat.findGreatest_le (P := At (s, v)) n
    generalize Nat.findGreatest (At (s, v)) n = j at hs hv le
    have pre := chosen_prefix t count.val le
    have lv : v.val.length = (chosen t count.val j).length := by rw [← hv]; simp
    have := pre.length_le
    simp only [watch.choose_loop.body, lift_eq, ct.open, bind_tc_ok]
    split
    swap; · exact (spec_ok _).2 (hv.trans (pre.eq_of_length (by scalar_tac)))
    have lt : j < n := lt_of_le_of_ne le fun c => by subst c; scalar_tac
    have next (s' v') (h : At (s', v') (j + 1)) : (∃ i ≤ n, At (s', v') i) ∧ n - Nat.findGreatest (At (s', v')) n < n - j :=
      ⟨⟨_, lt, h⟩, by have := Nat.le_findGreatest lt h; have := Nat.findGreatest_le (P := At (s', v')) n; omega⟩
    refine spec_bind (Mldsa.byte_spec s hs) ?_
    rintro ⟨b, s'⟩ ⟨hb, hs'⟩
    refine spec_bind (core.num.Usize.next_power_of_two_spec _ (by omega)) fun p hp => spec_bind (Usize.sub_spec (by have := Nat.two_pow_pos (Nat.clog 2 count.val); simp; omega)) fun u hu => ?_
    have ex : (UScalar.cast .Usize b &&& u).val = (t j).val % 2 ^ Nat.clog 2 count.val := by
      rw [UScalar.val_and, hu.1, hp, pw, ← hb, ← Nat.and_two_pow_sub_one_eq_mod]; simp [byte]
    have step := chosen_succ t count.val j
    dsimp only at step
    rw [← ex, ← hv] at step
    split
    swap; · exact (spec_ok _).2 (next _ _ ⟨hs', by rw [step, if_neg (by scalar_tac)]; simp⟩)
    refine spec_bind (has_spec W _ _) fun c hc => ?_
    rw [deref_val] at hc
    cases c
    · rw [if_neg (by simp), push_eq v _ (by omega), bind_tc_ok]
      exact (spec_ok _).2 (next _ _ ⟨hs', by rw [step, if_pos ⟨by scalar_tac, by simpa using hc⟩, toVec_val (by simp; omega)]; simp [nats]⟩)
    · exact (spec_ok _).2 (next _ _ ⟨hs', by rw [step, if_neg (·.2 (hc.1 rfl))]; simp⟩)
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have perm := List.mergeSort_perm (chosen t count.val n) (· ≤ ·)
  refine spec_bind (Maps.sort_unstable_spec core.cmp.OrdUsize _) fun u hu => (spec_ok _).2 ⟨?_, ?_, by rw [perm.length_eq]; omega, fun y hy => ?_⟩
  · rw [List.mergeSort_eq_insertionSort, ← hv]
    exact (congrArg nats hu).trans (List.map_insertionSort _ _ _ _ fun _ _ _ _ => Iff.rfl)
  · exact ((List.pairwise_mergeSort' (· ≤ ·) _).and (perm.nodup_iff.2 (chosen_nodup ..))).imp fun h => lt_of_le_of_ne h.1 h.2
  · simpa using (List.mem_filter.1 (List.mem_eraseDups.1 (perm.mem_iff.1 hy))).2

/-- The draw keeps all but the set. -/
theorem drawn_spec (W : Words64) {g w₀ w} (K : Kept' g w₀) (r : Relay) (e : drawnAt r w₀ = some w) :
    (if r.desk.views.deref.len < 2#usize then Watch.draw w₀ else ok w₀) ⦃ x => x = w ∧ Kept' g w ∧ ∃ a, w = { w₀ with audited := a } ⦄ := by
  unfold drawnAt at e
  split at e <;> rename_i c
  swap
  · cases e; rw [if_neg (by simpa using c)]; exact (spec_ok _).2 ⟨rfl, K, _, rfl⟩
  obtain ⟨S, eS, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [if_pos (by simpa using c)]
  simp only [Watch.draw, unwrap_eq, bind_tc_ok]
  have len : w₀.audited.len.val = (audited w₀).length := by simp [audited]
  refine spec_bind (choose_spec (K := S) W _ _ _ w₀.audited.len K.count (by simpa using K.eight) (by rw [len]; exact eS)) fun v ⟨hv, f1, f2, f3⟩ => (spec_ok _).2
    ⟨by rw [words_to hv], ⟨K.row, K.source, ?_⟩, _, rfl⟩
  simp only [audited, count, words_to hv, hv]
  exact ⟨f1, (f2.trans len).trans_le K.audited.2.1, f3⟩

theorem new_spec {aes} (E : Sound aes) {g} (G : FirmGroup g) (t U salts o) (size : Usize) (k) (V : Valid t) (S : Serves t g.profile) :
    Runs (fun a y => (a.1, bytes a.2.val) = y ∧ FitWatch g y.1) (Watch.new (g, t) (U, salts) (o, size) k) (requests g t U salts o size.val k) := by
  have W := E.words
  have most := (L.sets W).1
  rw [runs_iff]
  unfold requests Watch.new
  simp only [uncurry_apply_pair, lift_eq, bind_tc_ok, none_slice, copy_eq (core.clone.CloneArray 64#usize core.clone.CloneU8) array_clone]
  refine .step (P := fun c : Bool => c = true ↔ if o.attempts.val = 0 then size.val = 0 else 0 < size.val ∧ size.val < o.attempts.val)
    (by split_ifs <;> simp <;> scalar_tac) fun c hc => ?_
  obtain ⟨n, en, hn, -⟩ := spec_imp_exists (ones_spec U)
  obtain ⟨f, ef, hf⟩ := spec_imp_exists ((L.orders W).2.2 o).2
  simp only [en, ef, bind_tc_ok]
  refine .test (fun d => ?_) fun d => ?_
  swap
  · split_ifs with d0 d1 d2 d3 <;> first | exact (spec_ok _).2 rfl | skip
    exact absurd ⟨hc.1 d1, by scalar_tac, by scalar_tac, hf.1 d0⟩ d
  obtain ⟨d1, d2, d3, d4⟩ := d
  rw [if_pos (hf.2 d4), if_pos (hc.2 d1), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  refine .step (SeedEngine.Proof.short_spec k _ _ (by unfold Label; decide +kernel)) fun a ha => ?_
  simp only [ct.open, bind_tc_ok]
  refine .step ((L.orders W).2.2 _).1 fun body hb => ?_
  rw [show joined _ = [0] by simp [joined, parts]; rfl] at ha
  simp only [salted_of ha, bytesOf_of hb]
  refine .ask fun birth e => .demand fun lb => ?_
  have eb : birth.body = body := by
    obtain ⟨b, e', k⟩ := spec_imp_exists ((SeedEngineFirm.Proof.births_holds W).1 ⟨g.kid, g.setup, U, 0#u32, body, vec salts.val⟩ (sliceOf (vec []))
      (by simp only [toVec_le salts.property]; scalar_tac))
    cases ok_inj (e.symm.trans e'); exact k.2.2.2.1
  rw [e, bind_tc_ok]
  refine .step (((L.sources W).2.2.2 _ G.row).1 birth lb) fun x hx => .clear (fun s es => ?_) fun e u => ?_
  swap; · rw [u] at hx; rw [matches_err' hx]; simp only [bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 rfl
  rw [es] at hx
  obtain ⟨s', rfl, e'⟩ := matches_ok' hx
  obtain rfl : s = s' := e'.symm
  have I := source_of es
  refine .call (fun ⟨Y, P⟩ e => .ask fun r er => .pure ?_) fun e u => ?_
  swap; · simp only [u, bind_tc_ok, go_on, stop_at, passed_on]; exact (spec_ok _).2 rfl
  simp only [e, er, bind_tc_ok, go_on, uncurry_apply_pair, Watch.of, wrap_eq, bind_assoc, ← zero_digest, ← toVec_nil]
  have same : s.order.attempts.val = o.attempts.val := by
    have b := I.body.2
    rw [(sourceOf_ok es).2, eb, hb] at b
    exact congrArg (·.attempts.val) ((L.orders W).2.1 s.order { o with late := a } I.body.1 d4 b)
  have fit : (List.range size.val).Pairwise (· < ·) ∧ (List.range size.val).length ≤ min 8 (s.order.attempts.val - 1) ∧
      ∀ y ∈ List.range size.val, y < s.order.attempts.val := by
    refine ⟨List.pairwise_lt_range, ?_, fun y m => ?_⟩ <;> simp only [List.length_range, List.mem_range] at * <;> split_ifs at * <;> omega
  refine spec_bind ((L.sources W).2.1 size (by omega)) fun v hv => ?_
  refine spec_bind ((SeedEngine.Proof.requests_holds W).1 _ (sliceOf (vec [])) ?_ ?_).1 fun out ho => (spec_ok _).2 ⟨by rw [words_to hv, ho], ⟨I, V, S⟩,
    by simpa only [audited, count, words_to hv, hv] using fit, (L.programs W _ _ _ G.row I).2.2.1 Y P e, vec_nil, vec_nil, vec_nil, vec_nil, vec_nil, vec_nil⟩
  · have := congrArg List.length hb; simp [bodyOf] at this ⊢; omega
  · simp only [toVec_le salts.property]; scalar_tac

omit L in
theorem last_eq (I : Inquiry) (j) : Inquiry.last I j = match I.run with
    | some (r, R) => thenMap (rowsSheet seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent R j none r) fun x => (x.1, { I with run := some (r, x.2) })
    | none => .ok (I.shadows.val.getLast?.elim (.Err .Order) .Ok, { I with shadows := vec I.shadows.val.dropLast }) := by
  unfold Inquiry.last
  rcases I.run with _ | ⟨r, R⟩
  · obtain ⟨⟨o, v⟩, e, rfl, h⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global I.shadows)
    simp only [e, bind_tc_ok, uncurry_apply_pair, ← toVec_of h]
    cases I.shadows.val.getLast? <;> simp [core.option.Option.ok_or]
  · simp only [case.Rows.sheet, rowsSheet, thenMap, uncurry_apply_pair, lift_eq, bind_tc_ok, one_slice, map_bind, bind_assoc]
    refine bind_congr fun s => bind_congr fun ⟨x, _, _⟩ => ?_
    cases x <;> simp <;> rfl

end Refine.FrazilRobust.Proof.Watcher
