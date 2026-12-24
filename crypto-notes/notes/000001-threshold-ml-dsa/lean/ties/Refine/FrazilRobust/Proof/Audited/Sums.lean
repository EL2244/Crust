import Refine.FrazilRobust.Statement.Audited
import Refine.FrazilRobust.Proof.Ahead.Passes
import Refine.SeedEngine.Proof.K
/-! # (A2) and single keys -/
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
open frazil.sources (Want)
open Refine.Frazil.Batch (at_vec passed_on)

theorem pairsOf_length (l : List ℕ) : 2 * (pairsOf l).length + l.length = l.length * l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [pairsOf, List.length_append, List.length_map, List.length_cons]; nlinarith
theorem mem_pairsOf {l : List ℕ} {e} (h : e ∈ pairsOf l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    obtain c | c := List.mem_append.1 h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 c
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hx⟩
    · exact ⟨List.mem_cons_of_mem _ (ih c).1, List.mem_cons_of_mem _ (ih c).2⟩
theorem pairs_count (n k : ℕ) (h : 2 * k + n = n * n) : n + k = n * (n + 1) / 2 := by rw [Nat.mul_succ]; omega
theorem keys_length {p t} (R : Row p t) {a : Site} (h : a.Fits p) : a.keys.length = p.t.val * (p.t.val + 1) / 2 := by
  have := pairsOf_length (rising a.members)
  rw [show (rising a.members).length = p.t.val from h.panels.2.1.trans R.panel] at this
  rw [Site.keys, List.length_append, List.length_map, List.length_map, show (rising a.members).length = p.t.val from h.panels.2.1.trans R.panel, pairs_count _ _ this]
theorem keys_small {p} {a : Site} (h : a.Fits p) : ∀ w ∈ a.keys, w.1 < 2 ^ 55 ∧ w.2.1 = 0 := by
  intro w hw
  obtain c | c := List.mem_append.1 hw <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 c
  exacts [noise_small h (rising_lt hx), term_small h (rising_lt (mem_pairsOf hx).1) (rising_lt (mem_pairsOf hx).2)]
theorem each_le {p t} (R : Row p t) : p.t.val * (p.t.val + 1) ≤ 306 := Nat.mul_le_mul R.n.2.2.1 (Nat.succ_le_succ R.n.2.2.1)
theorem each_spec {p t} (R : Row p t) {β} {k : Usize → Result β} {Q} (h : ∀ e : Usize, e.val = p.t.val * (p.t.val + 1) / 2 → k e ⦃ Q ⦄) : (do
    let i1 ← Array.index_usize p.panels 1#usize
    let i2 ← Array.index_usize p.panels 1#usize
    let i3 ← i2 + 1#usize
    let i4 ← i1 * i3
    let e ← i4 / 2#usize
    k e) ⦃ Q ⦄ := by
  have := each_le R; have := usize_big; have := R.n
  obtain ⟨n, e, hn⟩ := spec_imp_exists (Array.index_usize_spec p.panels 1#usize (by simp))
  have hn : n.val = p.t.val := by rw [← R.panel, panelSize, SeedEngine.Proof.Gr.nats_at, hn, getElem!_pos]; rfl
  simp only [e, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun a ha => spec_bind (Usize.mul_spec (by rw [ha, hn]; simp; omega)) fun b hb => ?_
  exact spec_bind (Usize.div_spec _ (by simp)) fun c hc => h c (by rw [hc, hb, ha, hn]; rfl)
theorem flatMap_part {α β : Type} {l : List α} {f : α → List β} {n} (h : ∀ x ∈ l, (f x).length = n) {i} (hi : i < l.length) :
    ((l.flatMap f).drop (n * i)).take n = f l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    rcases i with _ | i
    · simp [← hx]
    · rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' hx]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
theorem flatMap_len {α β : Type} {l : List α} {f : α → List β} {n} (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left h]; simp [Nat.mul_comm]
theorem of_mapM {α β : Type} {f : α → Option β} {l : List α} {z : List β} (h : l.mapM f = some z) : z.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = z[i]? := by
  induction l generalizing z with
  | nil => cases h; simp
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, u, hu, rfl⟩ := h
    exact ⟨by simp [(ih hu).1], fun i hi => by cases i <;> simp [ha, (ih hu).2]⟩
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {u v a b} (h : List.Forall₂ R u v) (r : R a b) : List.Forall₂ R (u ++ [a]) (v ++ [b]) :=
  List.rel_append h (.cons r .nil)

variable [X : Ext] [L : Laws]
theorem audited_keys (W : Words64) {g s t} (R : Row g.profile t) (I : IsSource g s) {K : List ℕ} (h : ∀ y ∈ K, y < s.order.attempts.val) :
    ∀ y ∈ K, (siteOf g.profile s y).keys.length = g.profile.t.val * (g.profile.t.val + 1) / 2 := fun y hy =>
  keys_length R (site_fits W R.robust I ((h y hy).trans_le (counts_of W R.robust I).attempts))
theorem has_spec (W : Words64) (K : Slice Usize) (y : Usize) : audit.has K y ⦃ c => (c = true ↔ y.val ∈ nats K.val) ⦄ :=
  spec_mono ((((L.sets W).2 0#usize (by simp)).2.2.1 K).1 y) fun _ hc =>
    hc.trans ⟨mem_nats, fun h => by obtain ⟨z, hz, e⟩ := List.mem_map.1 h; rwa [← UScalar.eq_of_val_eq e]⟩
omit X L in
theorem audited_lt {b : Bench} (C : Core b) : ∀ y ∈ b.audited, y < b.work.source.order.attempts.val := fun _ hy => by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact C.audited.2.2 z hz
theorem points_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (C : Core b) :
    Ahead.points b.work b.holder ⦃ x => elsK x.k.val = b.points aes ∧ x.k.val.length ≤ 2 ^ 11 ⦄ := by
  have W := E.words
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  have N := (counts_of W R.robust I).attempts
  have := each_le R; have : b.work.audited.val.length ≤ 8 := C.audited.2.1; have := usize_big
  unfold Ahead.points Ahead.points_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Want) => v.val.map wish = keysOf b.group.profile b.work.source (b.audited.take k) ∧ v.val.length ≤ 153 * k)
    (fun v => v.val.map wish = keysOf b.group.profile b.work.source b.audited ∧ v.val.length ≤ 2 ^ 11) _ _ _ (by simp) (by simp [keysOf]) ?_ ?_) fun w ⟨hw, lw⟩ => ?_
  · rintro i it it' v hi e ⟨h, l⟩
    have hi : i.val < b.work.audited.val.length := by simpa using hi
    have lt := C.audited.2.2 _ (List.getElem_mem hi)
    simp only [Ahead.points_loop.body, e, bind_tc_ok, uncurry_apply_pair, group_eq, at_vec _ i hi]
    refine spec_bind (site_spec W R.robust I _ (lt.trans_le N)) fun a ⟨ea, F⟩ => spec_bind ((L.sites W _ R.robust).2 a F).1 fun u hu => ?_
    have lu : u.val.length ≤ 153 := by rw [← List.length_map wish, hu, keys_length R F]; omega
    refine spec_bind (extend_spec' _ (fun _ => rfl) v _ (by rw [deref_val]; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hz]; omega⟩
    rw [hz, List.map_append, deref_val, hu, h, ea, Batch.take_next _ (show i.val < b.audited.length by simpa [Bench.audited] using hi)]
    simp [keysOf, Bench.audited, nats, Bench.group]
  · rintro it it' v e ⟨h, l⟩
    simp only [Ahead.points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Bench.audited])] at h, by simp at l; omega⟩
  have small : ∀ x ∈ w.val, x.block.val < 2 ^ 55 ∧ x.slot.val = 0 := fun x hx => by
    obtain ⟨y, hy, u⟩ := List.mem_flatMap.1 (hw ▸ List.mem_map_of_mem hx : wish x ∈ _)
    exact keys_small (site_fits W R.robust I ((audited_lt C y hy).trans_le N)) _ u
  simp only [lift_eq, bind_tc_ok]
  refine spec_mono (L.expands _ aes E b.holder.keys b.work.source.rid w.deref _ (L.seeded _ H.holds.keys.1) ⟨by simp; omega, by simpa using fun x hx => (small x hx).1⟩
    ⟨by simp [none_slice, vec_nil], by simp [none_slice, vec_nil]⟩ fun x hx => by rw [(small x (by simpa using hx)).2]; exact R.valid.2.2.2.2.1).1 fun x hx =>
    ⟨by rw [hx.k, Bench.points, pointsOf, ← hw, deref_val]; simp [wish], ?_⟩
  have := congrArg List.length hx.k
  simp [elsK] at this; omega

theorem summed_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (C : Core b)
    (F : ∀ y ∈ b.audited, ∃ n ∈ heldNonce b.work y, b.Formed y n) (late : Slice U8) {z} (hz : b.totals aes (bytes late.val) = some z) :
    Ahead.summed b.work b.holder late ⦃ r => ∃ v, r = .Ok v ∧ List.Forall₂ IsTotals v.val z ∧ (∀ s ∈ z, s.Fits (deg b.group.profile)) ∧ z.length ≤ 8 ⦄ := by
  have W := E.words
  have R : Row b.group.profile _ := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  have := each_le R; have l8 : b.work.audited.val.length ≤ 8 := C.audited.2.1; have := usize_big; have := R.m
  have deg : b.degree = deg b.group.profile := R.deg
  obtain ⟨lz, hz⟩ := of_mapM hz
  have la : b.audited.length = b.work.audited.val.length := nats_length _
  have each := audited_keys W R I (audited_lt C)
  unfold Ahead.summed Ahead.summed_loop
  simp only [group_eq, bind_tc_ok]
  refine spec_bind (points_spec E H C) fun x ⟨hx, _⟩ => each_spec R fun e he => ?_
  have lx : x.k.val.length = e.val * b.audited.length := by
    have := congrArg List.length hx
    rw [Bench.points, pointsOf, List.length_map, keysOf, flatMap_len each] at this
    simpa [elsK, he] using this
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec audit.Sums × Bool) => s.2 = true ∧ List.Forall₂ IsTotals s.1.val (z.take k) ∧
    ∀ s ∈ z.take k, s.Fits b.degree) (fun s => s.2 = true ∧ List.Forall₂ IsTotals s.1.val z ∧ ∀ s ∈ z, s.Fits b.degree) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨v, _⟩ hi en ⟨rfl, hv, fit⟩
    have hi : i.val < b.work.audited.val.length := by simpa using hi
    have y : b.audited[i.val] = b.work.audited.val[i.val].val := by simp [Bench.audited, nats]
    obtain ⟨n, hn, form⟩ := F _ (List.getElem_mem (show i.val < _ by omega))
    have zi := hz i.val (by omega)
    rw [y] at hn form zi
    simp only [Option.mem_def.1 hn, Option.bind_eq_bind, Option.bind_some, List.getElem?_eq_getElem (show i.val < z.length by omega),
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at zi
    obtain ⟨w, hw, zi⟩ := zi
    obtain ⟨ln, at'⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 hn)
    have : e.val * (i.val + 1) ≤ e.val * b.audited.length := Nat.mul_le_mul_left _ (by omega)
    have : e.val * b.audited.length ≤ 153 * 8 := Nat.mul_le_mul (by omega) (by omega)
    have : e.val * (i.val + 1) = e.val * i.val + e.val := Nat.mul_succ ..
    simp only [Ahead.summed_loop.body, en, bind_tc_ok, uncurry_apply_pair, if_true, at_vec _ i hi, Ahead.sums_of, at_vec _ _ ln, at', unwrap_eq, bind_assoc]
    refine spec_bind (Usize.mul_spec (by omega)) fun a ha => spec_bind (Usize.add_spec (by simp; omega)) fun c hc => ?_
    refine spec_bind (Usize.mul_spec (by rw [hc]; simp; omega)) fun d hd => ?_
    rw [hc] at hd
    refine spec_bind (alloc.vec.Vec.index_Range_spec _ _ (by scalar_tac) (by scalar_tac)) fun keys ⟨hk, _⟩ => ?_
    have hk : elsK keys.val = pointsOf aes b.holder.keys b.work.source (b.site b.work.audited.val[i.val].val).keys := by
      rw [hk, List.slice, elsK, List.map_take, List.map_drop, ← elsK, hx, Bench.points, pointsOf, ← List.map_drop, ← List.map_take, keysOf,
        show d.val - a.val = e.val by scalar_tac, ha, he, flatMap_part each (show i.val < _ by omega), y]; rfl
    refine spec_bind ((L.blends W _ R.robust).1 _ _ late w hw) fun u hu => spec_bind ((((L.blends W _ R.robust).2 u w hu keys ?_).2 _ _ b.degree (by omega)
      (by simpa using form.1.1) (by simpa using (C.nonces.2 _ n hn).1))) fun s hs => ?_
    · have := congrArg List.length hk
      rw [pointsOf, List.length_map, Bench.site, ← y, each _ (List.getElem_mem _)] at this
      rw [hu.2.2.2.2.2, ← this]; simp [elsK]
    simp only [deref_val, hk, zi] at hs
    rw [push_eq v s (by have := hv.length_eq; simp at this; omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩ <;> rw [Batch.take_next z (by omega)]
    · rw [toVec_val (by have := hv.length_eq; simp at this ⊢; omega)]; exact forall₂_snoc hv hs.1
    · exact List.forall_mem_append.2 ⟨fit, List.forall_mem_singleton.2 hs.2⟩
  · rintro it it' ⟨v, _⟩ en ⟨rfl, hv, fit⟩
    rw [List.take_of_length_le (by simp; omega)] at hv fit
    simp only [Ahead.summed_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv, fit⟩
  rintro ⟨v, _⟩ ⟨rfl, hv, fit⟩
  exact (spec_ok _).2 ⟨v, rfl, hv, deg ▸ fit, by omega⟩

/-- The state of the code is that of the steps, it fits, and of the holder only the signer has changed. -/
def Same (h : Holder) (A : Ahead) (h' : Holder) (m : Shelf) (y : Bench) : Prop := (⟨A, h', m⟩ : Bench) = y ∧ FitBench y ∧ h' = { h with signer := h'.signer }

theorem sums_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Does (bytes ·.val = ·) (Same b.holder · b.holder b.shelf) (Ahead.sums b.work b.holder v) (summing aes (bytes v.val)) b := by
  have W := E.words
  have R := holder_row H
  have := R.m; have := usize_big
  unfold summing Ahead.sums
  refine Follows.step (P := (· = (b.work.stage, decide (b.work.stage = .Passed)))) (by cases b.work.stage <;> simp) ?_
  rintro _ rfl
  refine Follows.get (.test (fun ⟨c1, c2, c3⟩ => ?_) fun c => ?_) <;> simp only [uncurry_apply_pair, decide_eq_true_eq, empty_eq, bind_tc_ok, lift_eq]
  swap
  · split_ifs with d1 d2 d3 <;> first | exact (spec_ok _).2 ⟨rfl, rfl, B, rfl⟩ | skip
    all_goals exact absurd ⟨d1, by simpa using d2, by simpa [Bench.audited, nats] using d3⟩ c
  rw [if_pos (show b.work.stage = _ from c1), if_neg (by simp [c2]), if_neg (by simpa [Bench.audited, nats] using c3)]
  refine .test (fun d => ?_) fun d => ?_
  swap; · rw [if_pos (by simp at d; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl, B, rfl⟩
  rw [if_neg (by simp at d; scalar_tac)]
  refine .becomes (.map (.rich fun z hz => .pure ?_))
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ v (by simpa using d.symm)) fun v' ev => ?_
  rw [ev]
  have el : ((Array.repeat 32#usize 0#u8).from_slice v).val = v.val := Array.from_slice_val _ _ (by simpa using d)
  generalize (Array.repeat 32#usize 0#u8).from_slice v = late at el
  rw [salted_of (a := late) (by rw [el])]
  have B' : FitBench { b with work.late := some late } := ⟨B.shelf, ⟨B.source.1, recalls_to B.source.2 rfl⟩, B.nonces, B.kits, B.audited, B.stage⟩
  obtain ⟨-, -, F⟩ := show b.Tied ∧ _ by simpa only [show b.work.stage = _ from c1] using B.stage
  refine spec_bind (summed_spec E (b := { b with work.late := some late }) H (core_of B') F late.to_slice (z := z) (by rw [to_slice_val, el]; exact hz)) ?_
  rintro _ ⟨sums, rfl, hs, fit, l8⟩
  have ls := hs.length_eq
  obtain ⟨size, -, len', put⟩ := L.answers W _ R.robust
  simp only [go_on, bind_tc_ok, group_eq, open_slice_eq]
  refine spec_bind size fun c hc => ?_
  have : sums.val.length * c.val ≤ 8 * 2 ^ 12 := Nat.mul_le_mul (by omega) (by rw [hc, totalsSize]; omega)
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun n hn => spec_bind (alloc.vec.Vec.reserve_spec _ _ _ (by rw [hn]; simp; omega)) ?_
  rintro _ rfl
  unfold Ahead.sums_loop
  refine spec_bind (index_loop _ (fun k (out : alloc.vec.Vec U8) => bytes out.val = (z.take k).flatMap Totals.bytes ∧ out.val.length ≤ 2 ^ 12 * k)
    (fun out : alloc.vec.Vec U8 => bytes out.val = z.flatMap Totals.bytes) _ _ _ (by simp) (by simp) ?_ ?_) fun out ho => (spec_ok _).2 ⟨by exact ho, rfl, B', rfl⟩
  · rintro i it it' out hi en ⟨ho, lo⟩
    have hi : i.val < sums.val.length := by simpa using hi
    have f := fit _ (List.getElem_mem (show i.val < z.length by omega))
    simp only [Ahead.sums_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ i hi]
    refine spec_bind (put _ _ out (hs.get hi (by omega)) f (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by rw [hu, ho, Batch.take_next z (by omega), List.flatMap_append, List.flatMap_singleton]; rfl, ?_⟩
    rw [← bytes_length, hu, List.length_append, bytes_length, List.get_eq_getElem, (len' _ f).1, totalsSize]; omega
  · rintro it it' out en ⟨ho, -⟩
    simp only [Ahead.sums_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at ho⟩

theorem keys_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Does (bytes ·.val = ·) (Same b.holder · b.holder b.shelf) (Ahead.keys b.work b.holder v) (keying aes (bytes v.val)) b := by
  have := usize_big
  unfold keying Ahead.keys
  refine Follows.step (P := (· = (b.work.stage, decide (b.work.stage = .Passed)))) (by cases b.work.stage <;> simp) ?_
  rintro _ rfl
  simp only [uncurry_apply_pair, decide_eq_true_eq, core.slice.Slice.is_empty, bind_tc_ok]
  refine Follows.get (.step (P := fun now : Bool => now = true ↔ b.Passed ∧ b.work.late.isSome ∧ ¬ b.work.single) ?_ fun now hn => .test (fun c => ?_) fun c => ?_)
  · split_ifs <;> simp_all [Bench.Passed]
  swap
  · split_ifs with d1 d2 <;> first | exact (spec_ok _).2 ⟨rfl, rfl, B, rfl⟩ | skip
    exact absurd ⟨(hn.1 d1).1, (hn.1 d1).2.1, (hn.1 d1).2.2, by simpa [bytes] using d2⟩ c
  rw [if_pos (hn.2 ⟨c.1, c.2.1, c.2.2.1⟩), if_pos (by simpa [bytes] using c.2.2.2)]
  refine .becomes (.pure (spec_bind (points_spec E H (core_of B)) fun x ⟨hx, lx⟩ => spec_bind (Usize.mul_spec (by simp; omega)) fun n _ => ?_))
  unfold Ahead.keys_loop
  simp only [open_slice_eq, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (out : alloc.vec.Vec U8) => bytes out.val = (elsK (x.k.val.take k)).flatMap kBytes ∧ out.val.length = 32 * k)
    (fun out => bytes out.val = (elsK x.k.val).flatMap kBytes) _ _ _ (by simp) (by simp [elsK]) ?_ ?_) fun out ho => (spec_ok _).2
      ⟨hx ▸ ho, rfl, ⟨B.shelf, ⟨B.source.1, recalls_to B.source.2 rfl⟩, B.nonces, B.kits, B.audited, B.stage⟩, rfl⟩
  · rintro i it it' out hi en ⟨ho, lo⟩
    have hi : i.val < x.k.val.length := by simpa using hi
    simp only [Ahead.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ i hi]
    refine spec_bind ((SeedEngine.Proof.inK _ default default default default).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 out (by omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, by rw [hu, ho, Batch.take_next _ hi]; simp only [elsK, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton], ?_⟩
    rw [← bytes_length, hu, List.length_append, bytes_length, lo]; simp [kBytes]; omega
  · rintro it it' out en ⟨ho, -⟩
    simp only [Ahead.keys_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

end Refine.FrazilRobust.Proof.Ahead
