import Refine.FrazilRobust.Proof.Audited.Sums
import Refine.SeedEngine.Proof.Wire.Take
/-! # The commitments, and the marks of audited attempts -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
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
open Refine.Frazil.Batch (at_vec)

theorem split_bounded (w c n : ℕ) : Bounded c (2 ^ w) (split w c n) :=
  ⟨by simp [split], fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by positivity)⟩
theorem count_step {K : List ℕ} (h : K.Nodup) (k : ℕ) : K.countP (· < k + 1) = K.countP (· < k) + if k ∈ K then 1 else 0 := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    obtain ⟨c, h⟩ := List.nodup_cons.1 h
    simp only [List.countP_cons, ih h, List.mem_cons, decide_eq_true_eq]
    by_cases d : k = x
    · subst d; simp [c]
    · simp only [d, false_or]; split_ifs <;> omega
theorem count_le {K : List ℕ} (h : K.Nodup) (k : ℕ) : K.countP (· < k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [count_step h]; split_ifs <;> omega
theorem count_mono {K : List ℕ} (h : K.Nodup) {k n : ℕ} (hk : k ≤ n) : k - K.countP (· < k) ≤ n - K.countP (· < n) := by
  induction hk with
  | refl => rfl
  | step _ ih => have := count_le h ‹ℕ›; rw [count_step h]; split_ifs <;> omega
theorem low16 {v : alloc.vec.Vec U16} {l : List ℕ} (h : nats v.val = l) : vec (l.map fun x => (⟨.ofNat 16 x⟩ : U16)) = v := low_of h
theorem committed_fit {a} (h : FitReady a) (x w) : FitReady (Bench.committed x w a) := by
  unfold Bench.committed; split
  · refine ⟨h.data, (if_neg (by simp)).mpr ?_⟩
    obtain ⟨v, hv⟩ := small_words .U16 (l := split 14 1536 (number w)) fun y hy => ((split_bounded ..).2 y hy).trans (by decide)
    have l : v.length = 1536 := by simpa [split] using congrArg List.length hv
    rw [low16 (v := vec v) (by rw [toVec_val (by omega), hv]), toVec_val (by omega)]
    exact sized_of (hv ▸ split_bounded ..)
  · exact h

variable [X : Ext] [L : Laws]
theorem take_one_spec (W : Words64) (a : Option stock.Ready) (h : ∀ x ∈ a, FitReady x) (x) (b : Slice U8) (hb : b.val.length = 2688) :
    ahead.take_one a x b ⦃ good a' => good = true ∧ a' = a.map (Bench.committed (ident x) (bytes b.val)) ⦄ := by
  unfold ahead.take_one
  rcases a with _ | a
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  simp only [mark_ne, bind_tc_ok, Option.map_some, Bench.committed]
  by_cases c : a.mark = .Sent
  swap; · simp [c]
  rw [if_neg (by simp [c]), if_pos c]
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun n hn => ?_
  have hn : n.val = 1536 := hn
  refine spec_bind (SeedEngine.Proof.take_values_spec W b n 14#usize (by omega) (by simp)) fun r hr => ?_
  have lt : number (bytes b.val) < 2 ^ (14 * 1536) := by
    have := number_lt (bytes b.val)
    rwa [bytes_length, hb, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
  rw [hn, show (14#usize).val = 14 from rfl, unpack, if_pos ⟨by simp [hb], lt⟩] at hr
  obtain ⟨v, rfl, hv⟩ := matches_ok' hr
  have small := (sized_of (hv ▸ split_bounded 14 1536 _ : Bounded _ _ (nats v.val)))
  have l := small.1
  unfold ahead.take_one_loop
  refine spec_bind (index_loop _ (fun k (w : alloc.vec.Vec U16) => nats w.val = (nats v.val).take k) (fun w => nats w.val = nats v.val) _ _ _ (by simp)
    (by rw [(if_pos c).mp (h a rfl).w]; rfl) ?_ ?_) fun w hw => spec_bind ((L.digests W).2.2.1 x b) fun d hd => (spec_ok _).2 ⟨rfl, by
      rw [low16 (hw.trans hv), digestOf_of hd]⟩
  · rintro i it it' w hi en hw
    have hi : i.val < v.val.length := by simpa using hi
    have lw : w.val.length = i.val := by simpa [hi.le] using congrArg List.length hw
    simp only [ahead.take_one_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec v i hi, lift_eq, push_eq w _ (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := small.2 _ (List.getElem_mem hi)
    rw [toVec_val (by simp; omega), nats_append, hw, Batch.take_next _ (by simpa using hi)]
    simp [nats, UScalar.cast_val_eq]; omega
  · rintro it it' w en hw
    simp only [ahead.take_one_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hw⟩

theorem take_all_spec (W : Words64) {b : Bench} (C : Core b) (held : stock.Held) (F : FitHeld b.group held) (src : held.source = b.work.source) (body : Slice U8)
    (hb : body.val.length = 2688 * (b.work.source.order.attempts.val - b.audited.length)) : Ahead.take_all b.work held body ⦃ good held' => good = true ∧
      held' = { held with attempts := vec (held.attempts.val.mapIdx fun y a => if y ∈ b.audited then a else
        a.map (Bench.committed (bytes b.work.digest.val, y) (((bytes body.val).drop (2688 * (y - b.audited.countP (· < y)))).take 2688))) } ⦄ := by
  have la : held.attempts.val.length = b.work.source.order.attempts.val := src ▸ F.attempts.1
  have nodup : b.audited.Nodup := C.audited.1.imp Nat.ne_of_lt
  have all : b.audited.countP (· < b.work.source.order.attempts.val) = b.audited.length := List.countP_eq_length.2 (by simpa using audited_lt C)
  have hc : frazil.view.COMMITMENT.val = 2688 := by simp [frazil.view.COMMITMENT]
  have := body.property
  generalize eu : (held.attempts.val.mapIdx _) = u
  have lu : u.length = held.attempts.val.length := by simp [← eu]
  unfold Ahead.take_all Ahead.take_all_loop
  refine index_loop _ (fun k (s : stock.Held × Usize × Bool) => s.2.2 = true ∧ s.2.1.val = 2688 * (k - b.audited.countP (· < k)) ∧
    s.1 = { held with attempts := s.1.attempts } ∧ s.1.attempts.val = mix k u held.attempts.val) _ _ _ _ (by simp) ⟨rfl, by simp, rfl, mix_zero.symm⟩ ?_ ?_
  · rintro i it it' ⟨h, at', _⟩ hi en ⟨rfl, ha, eh, hm⟩
    dsimp only at ha eh hm hi
    have step := count_step nodup i.val
    have := count_mono nodup (show i.val + 1 ≤ _ from hi)
    have low := count_le nodup i.val
    have ui : u[i.val] = if i.val ∈ b.audited then held.attempts.val[i.val] else held.attempts.val[i.val].map (Bench.committed (bytes b.work.digest.val, i.val)
      (((bytes body.val).drop (2688 * (i.val - b.audited.countP (· < i.val)))).take 2688)) := by simp [← eu]
    simp only [Ahead.take_all_loop.body, en, bind_tc_ok, uncurry_apply_pair, if_true]
    refine spec_bind (has_spec W _ i) fun c hc' => ?_
    rw [deref_val] at hc'
    cases c
    · have c : i.val ∉ b.audited := by simpa [Bench.audited] using hc'
      rw [if_neg c] at step ui
      obtain ⟨li, now⟩ := List.getElem?_eq_some_iff.1 (hm ▸ mix_at lu (la ▸ hi) : h.attempts.val[i.val]? = _)
      simp only [Bool.false_eq_true, if_false, at_mut _ i li, now, bind_tc_ok, uncurry_apply_pair, bind_assoc]
      refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
      step as ⟨s, hs, ls⟩
      refine spec_bind (take_one_spec W _ (fun x hx => F.attempts.2 x (hx ▸ List.getElem_mem _)) _ s (ls.trans (by omega))) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      rw [uncurry_apply_pair, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Usize.add_spec (by omega)) fun k hk => (spec_ok _).2 ⟨_, rfl, rfl, by clear * - hk ha hc step low; dsimp only; omega, by rw [eh], ?_⟩
      rw [← mix_set lu (la ▸ hi), ui, ← hm, hs, ← ha, List.slice, bytes_take, bytes_drop, show j.val - at'.val = 2688 by omega]
      exact alloc.vec.Vec.set_val_eq ..
    · have c : i.val ∈ b.audited := hc'.1 rfl
      rw [if_pos c] at step ui
      exact (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, eh, hm.trans (mix_same lu (la ▸ hi) ui)⟩
  · rintro it it' ⟨h, _, _⟩ en ⟨rfl, -, eh, hm⟩
    simp only [Ahead.take_all_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [← toVec_of (hm.trans (la ▸ mix_all lu))]; exact eh⟩

omit X L in
theorem taking_core {b : Bench} (C : Core b) (body) : Core (b.taking body) :=
  ⟨fit_change C.shelf _ (fun _ => rfl) (fun _ => rfl) fun x hx => by
    have F := C.shelf.2.1 x (held_mem hx)
    refine ⟨F.source, ?_, F.kits, F.coins⟩
    simp only [toVec_le (show (x.attempts.val.mapIdx _).length ≤ _ by simp)]
    refine ⟨by simpa using F.attempts.1, fun a ha => ?_⟩
    obtain ⟨y, hy, e⟩ := List.mem_mapIdx.1 ha
    split at e
    · exact F.attempts.2 a (e ▸ List.getElem_mem hy)
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
      exact committed_fit (F.attempts.2 z (hz ▸ List.getElem_mem hy)) .., C.source, C.nonces, C.kits, C.audited, trivial⟩
theorem take_spec (W : Words64) {b : Bench} (B : FitBench b) (st : stock.Stock) (hs : st.val = b.shelf) (v : Slice U8) :
    Does (· = ·) (fun y => Same b.holder y.1 b.holder y.2.val) (Ahead.take b.work st v) (takes (bytes v.val)) b := by
  have C := core_of B
  have N : b.work.source.order.attempts.val ≤ 128 := B.source.1.body.1.1
  have le : b.audited.length ≤ b.work.source.order.attempts.val :=
    (List.countP_eq_length.2 (by simpa using audited_lt C)).symm.trans_le (count_le (C.audited.1.imp Nat.ne_of_lt) _)
  have la : b.audited.length = b.work.audited.val.length := nats_length _
  have hc : frazil.view.COMMITMENT.val = 2688 := by simp [frazil.view.COMMITMENT]
  have := usize_big
  have same : Same b.holder b.work b.holder st.val b := ⟨by rw [hs], B, rfl⟩
  unfold takes Ahead.take
  refine Follows.step (P := (· = (b.work.stage, decide (b.work.stage = .Passed)))) (by cases b.work.stage <;> simp) ?_
  rintro _ rfl
  refine Follows.get (.test (fun c => ?_) fun c => ?_) <;> simp only [uncurry_apply_pair, decide_eq_true_eq, bind_tc_ok, lift_eq]
  swap; · rw [if_neg (show ¬ b.work.stage = _ from c)]; exact (spec_ok _).2 ⟨rfl, same⟩
  rw [if_pos (show b.work.stage = _ from c)]
  refine .step (Usize.sub_spec (by simp; omega)) fun i hi => .step (Usize.mul_spec (by rw [hc]; omega)) fun n hn => ?_
  have hn : n.val = 2688 * (b.work.source.order.attempts.val - b.audited.length) := by rw [hn, hc, hi.1, la]; simp
  refine .test (fun d => ?_) fun d => ?_
  swap; · rw [if_pos (by simp at d; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, same⟩
  rw [if_neg (by simp at d; scalar_tac)]
  have ends (st' : stock.Stock) (e : st'.val = (b.taking (bytes v.val)).shelf) : (do
      let (A, s) ← Ahead.end b.work st'
      ok ((.Ok () : Res Unit), A, s)) ⦃ y => Matches (fun _ _ => True) y.1 (.ok ()) ∧ Same b.holder y.2.1 b.holder y.2.2.val (b.taking (bytes v.val)).ended ⦄ :=
    spec_bind (end_spec (b.taking (bytes v.val)) st' e) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨trivial, by rw [h.1, h.2]; rfl, ended_fit (taking_core C _), rfl⟩
  refine fun _ e => ok_inj e ▸ spec_bind (batch_spec st _) fun o ho => ?_
  rw [hs] at ho
  rcases o with _ | i
  · exact ends st (by rw [Bench.taking, Shelf.change, ← ho]; exact hs)
  have ho : b.shelf.batch (bytes b.work.digest.val) = some i.val := ho.symm
  have li := batch_lt ho
  obtain ⟨T, -⟩ := show b.Tied ∧ _ by simpa only [show b.work.stage = _ from c] using B.stage
  simp only [at_mut st i (hs ▸ li), bind_tc_ok, uncurry_apply_pair, show st.val[i.val]'(hs ▸ li) = b.shelf[i.val] by simp only [hs]]
  refine spec_bind (take_all_spec W C _ (B.shelf.2.1 _ (List.getElem_mem li)) (T _ (held_of ho)) v (by simpa using d)) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  rw [uncurry_apply_pair, if_pos rfl]
  exact ends _ (by rw [alloc.vec.Vec.set_val_eq, hs, Bench.taking, Shelf.change, ho, Option.elim, ← set_modify li])

omit X L in
theorem mark_at {m : Shelf} {g y h} (e : m.held g = some h) : m.attemptMark (g, y) = h.attempts.val[y]?.join.map (·.mark) := by
  simp only [Shelf.attemptMark, Shelf.attempt, e, Option.bind_some, Option.map_map]; rfl
omit X L in
theorem unmarked : Unmarked := by
  refine ⟨?_, fun b body y hy => ?_⟩
  · rintro b b' e out B ⟨r, O, S⟩ h y hy x
    obtain ⟨F, T, pos, none', -⟩ := show b.AllFormed ∧ _ by simpa only [S] using B.stage
    obtain ⟨l, hl, ll, -⟩ := formed_list (core_of B) F pos
    have N : b.work.source.order.attempts.val ≤ 128 := B.source.1.body.1.1
    unfold passes at h
    obtain ⟨_, _, u, ⟨⟩⟩ | ⟨_, _, u, h⟩ := acts_ok h
    cases ok_inj (acts_get b ▸ u)
    obtain ⟨_, _, u, ⟨⟩⟩ | ⟨i, _, u, h⟩ := acts_ok h
    obtain ⟨_, v, ⟨⟩⟩ := inside_ok u
    have ho : b.shelf.batch (bytes b.work.digest.val) = some i := by
      have := ok_inj v
      cases c : b.shelf.batch (bytes b.work.digest.val) <;> rw [c] at this <;> cases this; rfl
    obtain ⟨_, _, u, ⟨⟩⟩ | ⟨_, _, u, h⟩ := acts_ok h
    cases ok_inj u; cases ok_inj h
    have li := batch_lt ho
    have la : b.shelf[i].attempts.val.length = l.length := by rw [(B.shelf.2.1 _ (List.getElem_mem li)).attempts.1, T _ (held_of ho), ll]
    have no : b.shelf[i].attempts.val[y]'(by omega) = none := none' _ (held_of ho) _ (List.getElem_mem _)
    rw [mark_at (held_modify ho (by exact fun _ => rfl)), heldNonce]
    simp only [hl, reduce_some]
    rw [toVec_val (by simp; omega), toVec_val (by simp; omega)]
    clear h u v
    split <;> rename_i c <;> simp [show y < l.length by omega, la, no, show nats b.work.audited.val = b.audited from rfl, c, waitingOn]
  · simp only [Bench.taking, Shelf.change]
    cases ho : b.shelf.batch (bytes b.work.digest.val) with
    | none => rfl
    | some i =>
      rw [Option.elim, mark_at (held_modify ho (by exact fun _ => rfl)), mark_at (held_of ho), toVec_le (by simp)]
      simp [List.getElem?_mapIdx, hy]

end Refine.FrazilRobust.Proof.Ahead
