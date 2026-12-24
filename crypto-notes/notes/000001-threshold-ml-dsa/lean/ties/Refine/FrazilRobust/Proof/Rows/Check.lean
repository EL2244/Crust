import Refine.FrazilRobust.Proof.Rows.Base
import Refine.FrazilRobust.Proof.Batch
import Refine.SeedEngineFirm.Proof.Record
/-! # The case on the run for u -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open seed_engine.firm.mirror (Mirror)
open seed_engine.firm.account.record (Record Sent)
open Refine.Frazil.Proof (BOTH_val)

theorem nonces_told_spec (W : Words64) (m : Usize) (hm : Degree m.val) (b : Slice U8) (n : Usize) (hb : b.val.length = 30752 * n.val) :
    case.nonces_told m b n ⦃ r => ∃ v, r = .Ok v ∧ v.val.map (nats ·.val.val) = (List.range n.val).map fun a => nonceTold m.val (textAt (bytes b.val) a) ⦄ := by
  unfold case.nonces_told case.nonces_told_loop
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U64)) × Option Abort) => y.2 = none ∧
    y.1.val.map (nats ·.val.val) = (List.range k).map fun a => nonceTold m.val (textAt (bytes b.val) a)) (fun y => y.2 = none ∧
    y.1.val.map (nats ·.val.val) = (List.range n.val).map fun a => nonceTold m.val (textAt (bytes b.val) a)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨o, _⟩ hi e ⟨rfl, h⟩
    have lo : o.val.length = i.val := by simpa using congrArg List.length h
    simp only [case.nonces_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true]
    refine text_spec W b i (by omega) fun t ht lt => spec_bind (nonce_told_spec W nonces_holds m hm t) fun r hr => ?_
    rw [if_pos lt] at hr
    obtain ⟨x, rfl, hx⟩ := hr
    dsimp only
    step as ⟨o', ho⟩
    exact ⟨_, rfl, rfl, by simp [ho, h, hx, ht, List.range_succ]⟩
  · rintro it it' ⟨o, _⟩ e h
    simp only [case.nonces_told_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨o, _⟩ ⟨rfl, h⟩
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem laid_zeros (κ slot m count len : ℕ) : laid κ slot m count len (fun _ => List.replicate (m * len) 0) = List.replicate (m * len * count) 0 := by
  refine List.eq_replicate_iff.2 ⟨?_, fun x hx => ?_⟩
  · rw [laid, length_flatMap_eq _ _ (len * count) fun c hc => ?_, List.length_range]; · ring
    have := Nat.mul_le_mul_left len (List.mem_range.1 hc)
    rw [length_flatMap_eq _ _ len fun _ _ => by simp only [List.length_take, List.length_drop, List.length_replicate, mul_comm m, Nat.mul_succ] at *; omega, List.length_range]
  · simp only [laid, List.mem_flatMap] at hx
    obtain ⟨_, -, _, -, h⟩ := hx
    exact List.eq_of_mem_replicate (List.mem_of_mem_drop (List.mem_of_mem_take h))
theorem zero_words (n : Usize) {k : ℕ} (h : n.val = k) : alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ r => r = wordsOf (List.replicate k 0) ⦄ :=
  spec_mono (zeros_spec _ _ rfl n) fun r hr => (wordsOf_of (by simp [hr, nats, h])).symm
theorem of_slot {count κ s a : ℕ} (h0 : 0 < κ) (h : a < inSlotOf count κ s) : κ * a + s < count := by
  unfold inSlotOf at h
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h0, Nat.add_mul, mul_comm] at h
  omega

variable [X : Ext]
theorem fill_tracks (W : Words64) (M : Mirror) (row : batch.Row) (κ slot m : Usize) (x) (count : ℕ) (f : ℕ → List ℕ) (hm : m.val ≤ 8) (hc : count ≤ 128)
    (hr : row.minus.val < M.plan.nodes.val.length ∧ (SeedEngine.Batch.node M.plan row.minus.val).count.val = 256 * count)
    (hx : ∀ a < count, ∃ z ∈ x.val[κ.val * a + slot.val]?, nats z.val.val = f (κ.val * a + slot.val) ∧ z.val.val.length = m.val * 2816) :
    Tracks (case.fill_shadow M row (κ, slot) m x) (fun y r => r = .ok y ∧ y.plan = M.plan) (do
      let M ← ask (M.give_wide row.x (wordsOf (laid κ.val slot.val m.val count 2816 f)))
      let M ← ask (M.give_wide row.minus (wordsOf (laid κ.val slot.val m.val count 256 fun _ => List.replicate (m.val * 256) 0)))
      ask (M.give_wide row.key (wordsOf (List.replicate (m.val * 2816) 0)))) := by
  have := huge W
  have B := BOTH_val
  have : m.val * 256 * count ≤ 8 * 256 * 128 := Nat.mul_le_mul (by omega) hc
  simp only [case.fill_shadow, Mirror.impl.plan, bind_tc_ok, laid_zeros]
  refine .step (SeedEngine.Batch.Proof.count_spec _ _ hr.1) fun a ha => .step (Usize.div_spec a (y := 256#usize) (by simp)) fun c hc' => ?_
  obtain rfl : count = c.val := by rw [hc', ha, hr.2]; simp
  refine .step (planes_spec W x κ slot m c f hm hc hx) fun v hv => .ask fun M1 e1 => ?_
  rw [wordsOf_of hv] at e1
  rw [e1, bind_tc_ok]
  refine .step (Usize.mul_spec (x := m) (y := 256#usize) (by simp; omega)) fun i hi => .step (Usize.mul_spec (x := i) (y := c) (by rw [hi]; simp; omega)) fun n hn =>
    .step (zero_words n (k := m.val * 256 * c.val) (by rw [hn, hi]; rfl)) fun _ h => .ask fun M2 e2 => ?_
  rw [h, e2, bind_tc_ok]
  refine .step (Usize.mul_spec (x := m) (by rw [B]; omega)) fun i hi => .step (zero_words i (k := m.val * 2816) (by rw [hi, B])) fun _ h => .tail (.ask fun M3 e3 => .pure ?_)
  rw [h, e3, spec_ok, steady _ _ _ _ e3, steady _ _ _ _ e2, steady _ _ _ _ e1]
  exact ⟨rfl, rfl⟩
theorem check_spec (W : Words64) {g : Group} (hp : Robust g.profile) {t : Terms} (ht : Valid t) {s} (hs : IsSource g s) (last : Digest) (texts : Slice U8)
    {S : Type} (I : Sent S) (sent : S) :
    Runs (fun a y => (bytes a.1.val, a.2) = y) (case.check I t (s, last) texts sent) (checkShadow I t s (bytes last.val) (bytes texts.val) sent) := by
  have := huge W
  have z := source_sizes hp hs
  simp only [runs_iff, case.check, checkShadow, uncurry_apply_pair]
  refine .call (fun ⟨O, G⟩ e => ?_) fun a e => by simp [e]
  obtain ⟨E, eE, hm, he, -⟩ := spec_imp_exists (SeedEngine.Proof.small_spec _ ht)
  rw [← he] at hm ⊢
  refine .ask fun ⟨n, rings⟩ e' => ?_
  simp only [e, e', eE, bind_tc_ok, branch_ok, uncurry_apply_pair]
  refine .call (fun ⟨M, r⟩ e => ?_) fun a e => by simp [e]
  simp only [e, bind_tc_ok, branch_ok, uncurry_apply_pair, bytes_length]
  refine .step described_spec fun c hc => .step (Usize.mul_spec (x := c) (y := s.order.attempts) (by scalar_tac)) fun l hl => ?_
  refine .test (fun lb => ?_) fun lb => by rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac)]
  refine .demand fun ⟨d1, d2, d3⟩ => .step (nonces_told_spec W E.m hm texts _ lb) ?_
  rintro _ ⟨x, rfl, hx⟩
  have lx : x.val.length = s.order.attempts.val := by simpa using congrArg List.length hx
  simp only [bind_tc_ok, branch_ok, lift, giveRows, case.check_loop]
  refine .both (P := fun y r => r = .ok y) (.fold _ _ _ (fun _ (y : Mirror) r => r = .ok y ∧ y.plan = M.plan) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_
    (fun _ _ _ _ _ _ _ h => nomatch h.1) ?_) ?_ fun _ _ h => nomatch h
  · rintro i it it' y _ hi en ⟨⟨⟩, hy⟩
    have hi' : i.val < O.rows.val.length := by simpa using hi
    simp only [case.check_loop.body, en, bind_tc_ok, uncurry_apply_pair, vix, vat O.rows i hi', List.getElem_zipIdx, zero_add]
    refine .last (fill_tracks W y _ s.slots i E.m x.deref _ _ (by rcases hm with e | e | e <;> omega) ((inSlotOf_le z.1).trans z.2.2.2.1)
      (hy ▸ d1 (_, i.val) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi']))) fun a ha => ?_) fun y' _ h => (spec_ok _).2 ⟨_, rfl, h.1, h.2.trans hy⟩
    have lt := of_slot z.1 ha
    have e := congrArg (·[s.slots.val * a + i.val]?) hx
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lx ▸ lt), List.getElem?_range lt, Option.map_some, Option.some.injEq] at e
    exact ⟨_, by rw [deref_val]; exact List.getElem?_eq_getElem (lx ▸ lt), e, by simpa [nonceTold, nonceFrom, Batch.planes_length] using congrArg List.length e⟩
  · rintro it it' y _ en h
    simp [case.check_loop.body, en, h.1]
  rintro y _ ⟨⟩
  refine .pure (spec_bind (head_spec W _ s (body_length hs)) fun c1 ⟨h1, l1⟩ => spec_bind (extend_spec _ _ (by simp; omega)) fun c2 h2 =>
    spec_bind (beside_spec _) fun b hb => spec_bind (extend_spec _ _ (by simp [h2]; omega)) fun c3 h3 =>
    spec_bind ((SeedEngineFirm.Proof.records_holds W).2.2.1 r d2 d3) fun u hu => spec_bind (extend_spec _ _ ?_) fun c4 h4 => (spec_ok _).2 ?_)
  · have := congrArg List.length hu
    simp [SeedEngineFirm.Log.bytes, SeedEngineFirm.logIn, h3, h2, Function.comp_def] at this ⊢; omega
  · simp [h4, h3, h2, h1, hb, hu, case.CHECK]
theorem sheet_eq {S : Type} (I : Sent S) (R : case.Rows) (j : Usize) (k) (sent : S) : case.Rows.sheet I R j k sent = rowsSheet I R j k sent := by
  simp only [case.Rows.sheet, rowsSheet, lift, bind_tc_ok, sliceOf_list (s := (Array.make 1#usize [R.rid]).to_slice) (l := [R.rid]) (by simp)]
  refine bind_congr fun s => bind_congr ?_
  rintro ⟨_ | _, _, _⟩ <;> simp [pure]

end Refine.FrazilRobust.Proof.Shadow
