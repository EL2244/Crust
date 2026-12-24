import Refine.SeedEngine.Proof.Ring.Claims
import Refine.SeedEngine.Proof.Ring.Star
/-! # The claim from the rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

/-- What batch builds. -/
structure Raw (N : Usize) (val : W → ℕ) (P : Plan) (f : Folds) (s : store.Store) (c : check.ring.Side W) (ω : List (Lam N.val)) : Prop where
  en : c.n = N
  hp : Powers (num (Lam N.val) val) (genL N.val) (zetaL (deg P) N.val) (deg P) c.e c.powers.val
  lw : c.weights.val.length = Side.weights P f
  hw : Weighed P f (rd (inL N.val val) c.weights.val) ω
  he : c.entries.val.map view = if f.blocks.val = [] then [] else allEntries P f f.small.val.length
  hz : inL N.val val c.z = -inAt P f (seen N.val P s) ω (decide (f.blocks.val = [])) 0
  lo : c.others.val.length = f.further.val.length
  ho : ∀ a < f.further.val.length, rd (inL N.val val) c.others.val a = inAt P f (seen N.val P s) ω (decide (f.blocks.val = [])) (a + 1)
  lx : c.x.val.length ≤ 2 ^ 32
  ly : c.x.val.length = c.y.val.length
  hx : f.blocks.val ≠ [] → c.x.val ≠ [] ∧ c.x.val.map (inL N.val val) = (lines P f ω).flatMap (starLefts (seen N.val P s).points) ++
      (f.last.toList.map fun a => ((seen N.val P s).points a.1.val).getD 0 0) ∧
    c.y.val.map (inL N.val val) = (lines P f ω).flatMap (starRights (seen N.val P s).points) ++ f.last.toList.map fun _ => 0

variable (w64' : Words64) {N : Usize} (L : Laws I (num (Lam N.val) val)) (h56 : N.val ≤ 56)
include w64' L h56

theorem weigh_line_spec (line : Line) {c : Usize} (ring : line.ring = .Z c) (hc : c.val ≤ N.val) (hl : line.count.val < 2 ^ 32) {st t i} (without : U64)
    (ws : alloc.vec.Vec (Poly W)) (lw : ws.val.length < 2 ^ 32) (g : Gives st t (i + 32 * N.val * ws.val.length)) :
    check.ring.weigh_line I line N st without ws ⦃ st' r => r.val.length = ws.val.length + upto line.count.val 256 ∧
      Gives st' t (i + 32 * N.val * r.val.length) ∧ ∀ j < r.val.length, rd (inL N.val val) r.val j = if j < ws.val.length then rd (inL N.val val) ws.val j
        else lamOf N.val (read t (i + 32 * N.val * j) (32 * N.val)) * 2 ^ (N.val - c.val) ⦄ := by
  unfold check.ring.weigh_line check.ring.factor check.ring.weigh_line_loop
  simp only [ring, bind_assoc]
  refine spec_bind (sub_ok N c hc) fun d ed => ?_
  step as ⟨sh, esh⟩
  have esh : sh.val = 2 ^ (N.val - c.val) := by
    rw [esh, ed, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine spec_bind (L.of sh) fun k ek => spec_bind (ceil_ok _ _ (by simp)) fun stop es => ?_
  have es : stop.val = upto line.count.val 256 := by simpa [upto] using es
  have := upto_le line.count.val (b := 256) (by norm_num)
  refine index_loop _ (fun j (r : mldsa.keccak.Stream × alloc.vec.Vec (Poly W)) => r.2.val.length = ws.val.length + j ∧
    Gives r.1 t (i + 32 * N.val * r.2.val.length) ∧ ∀ j < r.2.val.length, rd (inL N.val val) r.2.val j = if j < ws.val.length then
      rd (inL N.val val) ws.val j else lamOf N.val (read t (i + 32 * N.val * j) (32 * N.val)) * 2 ^ (N.val - c.val)) _ _ _ _ (by simp)
    ⟨by simp, g, fun j hj => by rw [if_pos hj]⟩ ?_ ?_
  · rintro j it it' ⟨st, v⟩ hj e ⟨lv, gv, hv⟩
    dsimp only at lv gv hv
    simp only [check.ring.weigh_line_loop.body, e, bind_tc_ok, check.ring.drawn, bind_assoc]
    refine spec_bind (zero_spec L) fun z hz => spec_bind (lend_array z) ?_
    rintro ⟨z0, back⟩ ⟨ez, hback⟩
    refine spec_bind (lam_draw w64' N h56 gv) ?_
    rintro ⟨y, st'⟩ ⟨hy, g'⟩
    simp only [uncurry_apply_pair, bind_assoc]
    refine read_lam (x := genL N.val) L y fun a ha => spec_bind Batch.Proof.rule_row_weights fun _ _ => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (Batch.Proof.off_spec _ _) fun b eb => ?_
    simp only [eb, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    have lz : z0.val.length = 256 := by rw [ez]; exact len_array z
    refine spec_bind (add_scaled_spec L z0 a k lz.ge) fun u ⟨lu, hu⟩ => spec_bind (push_ok w64' v _ (by omega)) fun v' ev' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [ev']; omega, by rw [ev', List.length_append, List.length_singleton, Nat.mul_succ, ← Nat.add_assoc]; exact g',
      fun j' hj' => ?_⟩
    dsimp only at hj' ⊢
    rw [ev', rd_push]
    split
    · next c =>
      rw [if_neg (by omega), c, ← hy.2, elL_ev, ← ha, inL, ev, ev, mul_comm, ← sm_mul]
      refine sm_congr fun q _ => ?_
      rw [hback u (lu.trans lz), hu, ez, hz, ek, esh]; push_cast; ring
    · exact hv j' (by simp [ev'] at hj'; omega)
  · rintro it it' ⟨st, v⟩ e ⟨lv, g⟩
    simp only [check.ring.weigh_line_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, es ▸ lv, g⟩

variable (hf : RingFit N.val P f)
include hf
theorem weights_spec {st t i} (without : U64) (g : Gives st t i) : check.ring.weights I P f N st without ⦃ r st' =>
    r.1.val.length = Side.weights P f ∧ nats r.2.val = (List.range f.small.val.length).map (first P f) ∧
      Weighed P f (rd (inL N.val val) r.1.val) (drawL N.val t (Side.weights P f) i) ∧ Gives st' t (i + 32 * N.val * Side.weights P f) ⦄ := by
  obtain ⟨b1, -, b3, -⟩ := sizes hf
  unfold check.ring.weights check.ring.weights_loop
  refine spec_bind (index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec (Poly W) × alloc.vec.Vec Usize) =>
    r.2.1.val.length = first P f k ∧ nats r.2.2.val = (List.range k).map (first P f) ∧ Gives r.1 t (i + 32 * N.val * first P f k) ∧
    ∀ k' < k, ∀ j < Check.Wide.takes P (nth f k'), rd (inL N.val val) r.2.1.val (first P f k' + j) =
      lamOf N.val (read t (i + 32 * N.val * (first P f k' + j)) (32 * N.val)) * 2 ^ (N.val - low (line P (nth f k')).ring))
    (fun r => r.2.1.val.length = Side.weights P f ∧ nats r.2.2.val = (List.range f.small.val.length).map (first P f) ∧
      Weighed P f (rd (inL N.val val) r.2.1.val) (drawL N.val t (Side.weights P f) i) ∧ Gives r.1 t (i + 32 * N.val * Side.weights P f))
    _ _ _ (by simp) ⟨by simp [first], by simp [nats], by simpa [first] using g, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨st, ws, ss⟩ hk e ⟨lw, es, g, hw⟩
    dsimp only at lw es g hw
    have hk : k.val < f.small.val.length := by simpa using hk
    have s1 := first_succ (P := P) hk
    have s2 := first_le (P := P) (f := f) (k.val + 1)
    have ls : ss.val.length = k.val := by rw [← nats_length, es]; simp
    obtain ⟨-, ⟨c, ring, -, cn⟩, -⟩ := hf.lines _ (nth_mem hk)
    simp only [check.ring.weights_loop.body, e, bind_tc_ok]
    refine spec_bind (push_ok w64' ss _ (by omega)) fun ss' es' => small_cell k hk hf ?_
    refine spec_bind (weigh_line_spec w64' L h56 _ ring cn (line_sizes hf (nth_mem hk)).1 without ws (by omega) (lw ▸ g)) ?_
    rintro ⟨st', ws'⟩ ⟨l', g', h'⟩
    have l' : ws'.val.length = first P f (k.val + 1) := by rw [l', s1, lw]; rfl
    refine (spec_ok _).2 ⟨_, rfl, l', by rw [es', List.range_succ, List.map_append, ← es]; simp [nats, lw], l' ▸ g', fun k' hk' j hj => ?_⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c' | rfl
    · have := first_succ (P := P) (c'.trans hk)
      have : first P f (k' + 1) ≤ first P f k.val := by
        unfold first
        exact ((List.take_prefix_take_left (by omega)).sublist.map _).sum_le_sum (by simp)
      rw [h' _ (by omega), if_pos (by omega), hw k' c' j hj]
    · rw [h' _ (by omega), if_neg (by omega), ring, low]
  · rintro it it' ⟨st, ws, ss⟩ e ⟨lw, es, g, hw⟩
    simp only [check.ring.weights_loop.body, e, bind_tc_ok]
    simp only [vec_len_val, first_end] at lw es g hw
    refine (spec_ok _).2 ⟨_, rfl, lw, es, fun k hk j hj => ?_, g⟩
    have := first_succ (P := P) hk
    have := first_le (P := P) (f := f) (k + 1)
    rw [hw k hk j hj, drawL, getD_range_map, if_pos (by omega)]
  · rintro ⟨st, ws, ss⟩ h
    exact (spec_ok _).2 h

omit L h56 in
theorem start_at {starts : Slice Usize} (hs : nats starts.val = (List.range f.small.val.length).map (first P f)) (k : Usize)
    (hk : k.val < f.small.val.length) : Slice.index_usize starts k ⦃ a => a.val = first P f k.val ⦄ := by
  have l : starts.val.length = f.small.val.length := by simpa using congrArg List.length hs
  refine spec_mono (slice_at starts k (by omega)) fun a ha => ?_
  have := congrArg (·[k.val]?) hs
  simpa [nats, show starts.val[k.val]? = some a from ha, hk] using this

theorem sums_spec (ht : RowsThere P f s) (ws : Slice (Poly W)) (starts : Slice Usize) {ω} (lw : ws.val.length = Side.weights P f)
    (hs : nats starts.val = (List.range f.small.val.length).map (first P f)) (hw : Weighed P f (rd (inL N.val val) ws.val) ω) :
    check.ring.sums I P f s ws starts ⦃ r => r.val.length = 1 + f.further.val.length ∧ (∀ a ∈ r.val, Shaped (deg P) a) ∧
      ∀ a < r.val.length, rd (summed (num (Lam N.val) val) (genL N.val) (zetaL (deg P) N.val) (deg P)) r.val a =
        inAt P f (seen N.val P s) ω (decide (f.blocks.val = [])) a ⦄ := by
  have := hf.size.2
  rw [cap] at this
  unfold check.ring.sums check.ring.sums_loop0 check.ring.sums_loop1
  refine spec_bind (small_spec _ hf.ring.2.2) fun e he => spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun all ea => ?_
  obtain rfl : all = decide (f.blocks.val = []) := by rw [ea]; cases f.blocks.val <;> rfl
  refine spec_bind (add_ok w64' _ _ (by simp; omega)) fun k0 e0 => ?_
  have e0 : k0.val = 1 + f.further.val.length := by simpa using e0
  let S := summed (num (Lam N.val) val) (genL N.val) (zetaL (deg P) N.val) (deg P)
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (check.ring.Sums W)) => r.val.length = k ∧ ∀ a ∈ r.val, Shaped (deg P) a ∧ S a = 0)
    (fun r => r.1 = e ∧ r.2.val.length = k0.val ∧ ∀ a ∈ r.2.val, Shaped (deg P) a ∧ S a = 0) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro k it it' v hk ek ⟨lv, hv⟩
    simp only [check.ring.sums_loop0.body, ek, bind_tc_ok]
    refine spec_bind (new_spec (x := genL N.val) L (zetaL (deg P) N.val) e.m) fun a ha => spec_bind (push_ok w64' v a (by omega)) fun v' ev' => ?_
    rw [show e.m.val = deg P from he.2.1] at ha
    exact (spec_ok _).2 ⟨_, rfl, by simp [ev', lv], fun b hb => (List.mem_append.1 (ev' ▸ hb)).elim (hv b) fun c => by simpa [List.mem_singleton.1 c] using ha⟩
  · rintro it it' v ek h
    simp only [check.ring.sums_loop0.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨e', v0⟩ ⟨rfl, l0, h0⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec (check.ring.Sums W)) => r.val.length = 1 + f.further.val.length ∧ (∀ a ∈ r.val, Shaped (deg P) a) ∧
    ∀ a < r.val.length, rd S r.val a = (((List.range k).map (pairAt P f ω)).map fun l =>
      if spot f l.1 = a then rowSum (seen N.val P s) (decide (f.blocks.val = [])) l else 0).sum) _ _ _ _ (by simp)
    ⟨l0.trans e0, fun a ha => (h0 a ha).1, fun a ha => by rw [← rd_get ha, (h0 _ (List.getElem_mem ha)).2]; rfl⟩ ?_ ?_
  · rintro k it it' v hk ek ⟨lv, sv, hv⟩
    have hk : k.val < f.small.val.length := by simpa using hk
    have s1 := first_succ (P := P) hk
    have s2 := first_le (P := P) (f := f) (k.val + 1)
    have lo := hf.lines _ (nth_mem hk)
    have sz := line_sizes hf (nth_mem hk)
    simp only [check.ring.sums_loop1.body, ek, bind_tc_ok]
    refine small_cell k hk hf (spec_bind (start_at w64' hf hs k hk) fun a ea => spec_bind (slice_from ws a (by omega)) fun rest er => ?_)
    simp only [lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Line × Usize => r.1 = line P (nth f k.val) ∧ r.2.val = spot f (line P (nth f k.val))) (by
      unfold spot slotOf
      split
      · exact (spec_ok _).2 ⟨rfl, rfl⟩
      · refine (spec_ok _).2 ⟨rfl, ?_⟩
        cases (line P (nth f k.val)).slot <;> rfl) ?_
    rintro ⟨_, b⟩ ⟨rfl, es⟩
    simp only [uncurry_apply_pair] at es ⊢
    have hb : b.val < v.val.length := by
      have := lo.2.2.2.1
      unfold spot slotOf at es
      split at es
      · omega
      · next c => have := this.resolve_left c; omega
    refine spec_bind (vec_lend v b hb) ?_
    rintro ⟨u, back⟩ ⟨hu, hback⟩
    refine spec_bind (rows_spec w64' hf.ring.2.1 (by omega) lo ht (nth_mem hk) L (by omega) (by omega) e' he rest (ω.drop (first P f k.val))
      (by rw [er]; simp; omega) (fun g hg => by rw [er, rd_drop, ea, hw _ hk g hg, getD_drop]) _ u (sv u hu.mem)) fun u' ⟨h1, h2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_set, lv], fun c hc => ?_, fun c hc => ?_⟩
    · exact (List.mem_or_eq_of_mem_set (hback u' ▸ hc)).elim (sv c) fun e => e ▸ h1
    · rw [hback, List.length_set] at hc
      rw [hback, rd_set, List.range_succ, List.map_append, List.map_append, List.sum_append, ← hv c hc]
      by_cases e : c = b.val
      · subst e
        rw [if_pos ⟨rfl, hb⟩, hu.rd]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pairAt, ← es, if_true]
        exact h2
      · simp [e, pairAt, ← es, Ne.symm e]
  · rintro it it' v ek h
    simp only [check.ring.sums_loop1.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [vec_len_val, inAt, lines_eq] using h⟩

omit L h56 in
theorem entries_spec (starts : Slice Usize) (hs : nats starts.val = (List.range f.small.val.length).map (first P f)) :
    check.ring.entries P f starts ⦃ r => r.val.map view = if f.blocks.val = [] then [] else allEntries P f f.small.val.length ⦄ := by
  obtain ⟨b1, b2, b3, -⟩ := sizes hf
  have := big w64'
  unfold check.ring.entries check.ring.entries_loop
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b eb => ?_
  simp only [lift, bind_tc_ok]
  have e1 : (UScalar.cast_fromBool .Usize (decide (¬ b = true))).val = if f.blocks.val = [] then 0 else 1 := by
    rw [eb]; cases f.blocks.val <;> simp
  refine spec_bind (mul_ok w64' _ _ (by rw [e1]; simp; split <;> omega)) fun stop es => ?_
  have es : stop.val = if f.blocks.val = [] then 0 else f.small.val.length := by rw [es, e1]; split <;> simp
  refine index_loop _ (fun k (r : alloc.vec.Vec check.Entry) => r.val.map view = allEntries P f k) _ _ _ _ (by simp) (by simp [allEntries]) ?_ ?_
  · intro k it it' v hk ek hv
    have hk : k.val < f.small.val.length := by split at es <;> omega
    have s1 := first_succ (P := P) hk
    have s2 := first_le (P := P) (f := f) (k.val + 1)
    have lv := congrArg List.length hv
    have s3 := sum_range_le (fun k => Check.Wide.takes P (nth f k) * (line P (nth f k)).form.products.val.length) (show k.val + 1 ≤ _ from hk)
    rw [← sum_nth fun i => Check.Wide.takes P i * (line P i).form.products.val.length, List.range_succ, List.map_append, List.sum_append] at s3
    rw [List.length_map, allEntries_length] at lv
    simp only [check.ring.entries_loop.body, ek, bind_tc_ok]
    refine small_cell k hk hf (spec_bind (ceil_ok _ _ (by simp)) fun g eg => spec_bind (start_at w64' hf hs k hk) fun a ea => ?_)
    have eg : g.val = Check.Wide.takes P (nth f k.val) := by simpa [Check.Wide.takes, upto] using eg
    refine spec_bind (add_entries_spec _ g a v (by omega) (by unfold Check.Wide.groups at b2; simp at s3; rw [eg]; omega)) fun v' ev' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ev', hv, eg, ea, allEntries, allEntries, List.range_succ, List.flatMap_append]; simp
  · intro it it' v ek hv
    simp only [check.ring.entries_loop.body, ek, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, es]; split <;> simp [allEntries]

omit L h56 in
theorem star_entries_spec : check.ring.star_entries P f ⦃ r => r.val < 2 ^ 32 ⦄ := by
  obtain ⟨-, -, -, b4⟩ := sizes hf
  rw [sum_nth] at b4
  unfold check.ring.star_entries check.ring.star_entries_loop
  refine index_loop _ (fun k (r : Usize) => r.val = ((List.range k).map fun k => starLanes P (nth f k)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v hk ek hv
    have hk : k.val < f.small.val.length := by simpa using hk
    have s3 := sum_range_le (fun k => starLanes P (nth f k)) (show k.val + 1 ≤ _ from hk)
    obtain ⟨-, -, -, -, -, -, -, st⟩ := hf.lines _ (nth_mem hk)
    simp only [check.ring.star_entries_loop.body, ek, bind_tc_ok]
    rw [List.range_succ, List.map_append, List.sum_append, ← hv] at s3 ⊢
    refine small_cell k hk hf ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at s3 ⊢
    cases e : (line P (nth f k.val)).form.star with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp [starLanes, e]⟩
    | some a =>
      obtain ⟨G, p, -, -, -, cb⟩ := st a e
      obtain ⟨a1, a2⟩ := a
      have sl : starLanes P (nth f k.val) = (node P a2.val).count.val := by simp [starLanes, e]
      refine spec_bind (Batch.Proof.count_spec P a2 cb.1) fun c ec => spec_bind (add_ok w64' _ _ (by rw [ec]; omega)) fun o eo => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [eo, ec, sl]⟩
  · intro it it' v ek hv
    simp only [check.ring.star_entries_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv]; simpa using b4⟩

omit h56 in
theorem stars_spec (ht : RowsThere P f s) (c : check.ring.Side W)
    (hp : Powers (num (Lam N.val) val) (genL N.val) (zetaL (deg P) N.val) (deg P) c.e c.powers.val) (starts : Slice Usize) {ω}
    (lw : c.weights.val.length = Side.weights P f) (hs : nats starts.val = (List.range f.small.val.length).map (first P f))
    (hw : Weighed P f (rd (inL N.val val) c.weights.val) ω) (hx : c.x.val = []) (hy : c.y.val = []) :
    check.ring.Side.stars I c P f s starts ⦃ c' => c' = { c with x := c'.x, y := c'.y } ∧ c'.x.val.length < 2 ^ 32 ∧
      c'.x.val.map (inL N.val val) = (lines P f ω).flatMap (starLefts (seen N.val P s).points) ∧
      c'.y.val.map (inL N.val val) = (lines P f ω).flatMap (starRights (seen N.val P s).points) ⦄ := by
  obtain ⟨-, -, -, b4⟩ := sizes hf
  rw [sum_nth] at b4
  have h1 := hf.ring.2.1
  unfold check.ring.Side.stars check.ring.Side.stars_loop
  refine index_loop _ (fun k (c' : check.ring.Side W) => c' = { c with x := c'.x, y := c'.y } ∧
    c'.x.val.length = ((List.range k).map fun k => starLanes P (nth f k)).sum ∧ c'.y.val.length = c'.x.val.length ∧
    c'.x.val.map (inL N.val val) = ((List.range k).map (pairAt P f ω)).flatMap (starLefts (seen N.val P s).points) ∧
    c'.y.val.map (inL N.val val) = ((List.range k).map (pairAt P f ω)).flatMap (starRights (seen N.val P s).points)) _ _ _ _ (by simp)
    (by simp [hx, hy]) ?_ ?_
  · rintro k it it' d hk ek ⟨ed, lx, ly, ex, ey⟩
    have hk : k.val < f.small.val.length := by simpa using hk
    have s1 := first_succ (P := P) hk
    have s2 := first_le (P := P) (f := f) (k.val + 1)
    have s3 := sum_range_le (fun k => starLanes P (nth f k)) hk.le
    obtain ⟨-, -, c0, -, -, -, -, st⟩ := hf.lines _ (nth_mem hk)
    obtain ⟨-, -, -, there, -⟩ := ht.1 _ (nth_mem hk)
    simp only [check.ring.Side.stars_loop.body, ek, bind_tc_ok]
    refine small_cell k hk hf ?_
    simp only [List.range_succ, List.map_append, List.sum_append, List.flatMap_append, ← lx, ← ex, ← ey, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, starLefts, starRights, pairAt]
    cases e : (line P (nth f k.val)).form.star with
    | none => exact (spec_ok _).2 ⟨_, rfl, ed, by simp [starLanes, e], ly, by simp, by simp⟩
    | some a =>
      obtain ⟨G, p, ⟨p0, -⟩, eG, ca, cb⟩ := st a e
      obtain ⟨ta, tb⟩ := there a e
      have sz := (line_sizes hf (nth_mem hk)).2.2 a e
      obtain ⟨a1, a2⟩ := a
      dsimp only at ca cb ta tb sz
      have tG : Check.Wide.takes P (nth f k.val) = G := by unfold Check.Wide.takes upto; omega
      have dw : d.weights = c.weights := by rw [ed]
      have wa := HasPoints.wired ta
      have wb := HasPoints.wired tb
      rw [cnt, ca.2.2] at wa
      rw [cnt, cb.2.2] at wb
      refine spec_bind (start_at w64' hf hs k hk) fun a ea => ?_
      refine spec_bind (star_spec w64' L (root_L _) d (by rw [ed]; exact hp) s a1 a2 a (G := G) (p := p) (by omega) p0
        (by rw [ca.2.2] at sz; rw [Nat.mul_comm]; omega) wa wb (by rw [dw]; omega) (by omega) (by omega)) ?_
      rintro d' ⟨ed', u, v, eu, ev', lu, lv, huv⟩
      have l2 : ((seen N.val P s).points a2.val).length = 256 * p := by rw [HasPoints.length tb, cnt, cb.2.2]
      refine (spec_ok _).2 ⟨_, rfl, by rw [ed', ed], by simp [eu, lu, cb.2.2, starLanes, e], by simp [eu, ev', lu, lv, ly], ?_, ?_⟩
      · simp only [eu, List.map_append, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, l2]
        refine congrArg _ (ext_getD (by simp [lu]) fun j hj => ?_)
        have hj : j < 256 * p := by simpa [lu] using hj
        rw [rd_getD, getD_range_map, if_pos hj, show rd (inL N.val val) u j = _ from (huv j hj).1, starLeft, eG,
          Nat.mul_div_cancel_left _ (show 0 < 256 by norm_num)]
        refine sum_congr rfl fun q hq => ?_
        have := mem_range.1 hq
        rw [dw, ea, show rd (ev _ _) c.weights.val _ = _ from hw _ hk _ (by omega), HasPoints.getD h1 ta, pts, cnt, ca.2.2, rowWeight, getD_drop]
      · simp only [ev', List.map_append, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine congrArg _ (ext_getD (by simp [lv, l2]) fun j hj => ?_)
        have hj : j < 256 * p := by simpa [lv] using hj
        rw [rd_getD, show rd (inL N.val val) v j = _ from (huv j hj).2, HasPoints.getD h1 tb, pts, cnt, cb.2.2]
  · rintro it it' d ek ⟨ed, lx, -, ex, ey⟩
    simp only [check.ring.Side.stars_loop.body, ek, bind_tc_ok]
    simp only [vec_len_val] at lx ex ey
    exact (spec_ok _).2 ⟨_, rfl, ed, by omega, ex, ey⟩

omit w64' L h56 in
/-- The state that batch builds holds the claims of the slots. -/
theorem carries_of (a0 : f.alone = false) (ht : RowsThere P f s) {c : check.ring.Side W} {ω} (raw : Raw N val P f s c ω) :
    Carries N.val P f val 0 c ⟨fun now => claimIn P f (seen N.val P s) ω 0 (if f.blocks.val = [] then (seen N.val P s).points else now),
      (List.range' 1 f.further.val.length).map fun a => claimIn P f (seen N.val P s) ω a (seen N.val P s).points⟩ := by
  obtain ⟨en, hp, lw, hw, he, hz, lo, ho, lx, ly, hx⟩ := raw
  simp only [inAt_eq a0] at hz ho
  obtain ⟨-, b2, -, -⟩ := sizes hf
  have last := hf.last
  have all : ∀ l ∈ lines P f ω, (∀ p ∈ l.1.form.products.val, ((seen N.val P s).points p.1.val).length ≤ l.1.count.val) ∧
      (∀ a ∈ l.1.form.star, 256 ∣ ((seen N.val P s).points a.2.val).length) ∧ slotOf l.1 ≤ f.further.val.length := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have m := nth_mem (List.mem_range.1 hk)
    obtain ⟨-, -, -, sl, fw, -, -, st⟩ := hf.lines _ m
    obtain ⟨tf, -, -, there, -⟩ := ht.1 _ m
    refine ⟨fun p hp => ?_, fun a ha => ?_, sl.resolve_left (by simp [a0])⟩
    · rw [HasPoints.length (tf _ (mem_wires hp).1), cnt, (fw _ (mem_wires hp).1).2.2]; rfl
    · obtain ⟨G, p, -, -, -, cb⟩ := st a ha
      rw [HasPoints.length (there a ha).2, cnt, cb.2.2]; exact Nat.dvd_mul_right ..
  have le : c.entries.val.length = if f.blocks.val = [] then 0 else Check.Wide.groups P f := by
    have := congrArg List.length he
    rw [List.length_map] at this
    rw [this]; split
    · rfl
    · rw [allEntries_length, Check.Wide.groups, sum_nth]
  have le' : c.entries.val.length ≤ Check.Wide.groups P f := by rw [le]; split <;> omega
  have err : ∀ a, (claimIn P f (seen N.val P s) ω a (seen N.val P s).points).error (checkL N.val) =
      inAll P f (seen N.val P s) ω true a := fun a => claim_error _ _ _ fun l hl => ⟨(all l hl).1, (all l hl).2.1⟩
  have alone : f.blocks.val ≠ [] → f.further.val = [] := fun b => by
    cases e : f.last with
    | none => rw [e] at last; exact absurd last b
    | some m => rw [e] at last; exact last.2.1 a0
  refine ⟨⟨by rw [en], hp.small, ext_getD (by simp [hp.length]) fun k hk => ?_⟩, ⟨ly, by omega⟩, ⟨?_, fun e m => ?_⟩, ⟨?_, by simp⟩, fun now => ?_⟩
  · have hk : k < deg P := by simpa [hp.length] using hk
    rw [rd_getD, elW_eq, getD_range_map, if_pos hk]; exact hp.each k hk
  · rw [le]; by_cases b : f.blocks.val = [] <;> simp [b]
  · have := List.mem_map_of_mem (f := view) m
    rw [he] at this
    split at this
    · simp at this
    · exact lw ▸ entries_ok hf this
  · by_cases b : f.blocks.val = []
    · refine ext_getD (by simp [lo]) fun a ha => ?_
      have ha : a < f.further.val.length := by simpa [lo] using ha
      rw [rd_getD, elW_eq, ho a ha, List.map_map, List.range'_eq_map_range, List.map_map, getD_range_map, if_pos ha]
      simp only [Function.comp, err, b, decide_true, Nat.add_comm]
    · rw [alone b] at lo ⊢
      simp [List.eq_nil_of_length_eq_zero lo]
  · by_cases b : f.blocks.val = []
    · simp only [b, if_true, decide_true] at hz ⊢
      rw [err, elW_eq, hz, neg_neg]
    · have here : (lines P f ω).filter (inSlot 0) = lines P f ω := List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (by
        have := (all l hl).2.2
        rw [alone b] at this; simpa using this)
      obtain ⟨x0, ex, ey⟩ := hx b
      rw [if_neg b] at he
      obtain ⟨e1, e2⟩ := lanes_eq he hw now
      simp only [b, if_false, decide_false] at hz ⊢
      refine ⟨x0, ?_, ?_, by rw [claim_z, elW_eq, hz], ?_, ?_⟩ <;> simp only [claimIn, here, elW_eq, ex, ey, e1, e2]

omit w64' L h56 in
/-- The state that batch builds for the lines of one slot holds the claim of this slot. -/
theorem carries_alone (a0 : f.alone = true) (b : f.blocks.val ≠ []) (f1 : f.further.val.length = 1) {a : ℕ}
    (here : ∀ i ∈ nats f.small.val, slotOf (line P i) = a) {c : check.ring.Side W} {ω} (raw : Raw N val P f s c ω) :
    Carries N.val P f val 0 c ⟨fun now => claimIn P f (seen N.val P s) ω a now, [⟨[], [], [], [], 0⟩]⟩ := by
  obtain ⟨en, hp, lw, hw, he, hz, lo, ho, lx, ly, hx⟩ := raw
  obtain ⟨-, b2, -, -⟩ := sizes hf
  have all : ∀ l ∈ lines P f ω, slotOf l.1 = a := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact here _ (nth_mem (List.mem_range.1 hk))
  rw [if_neg b] at he
  have le : c.entries.val.length = Check.Wide.groups P f := by
    have := congrArg List.length he
    rwa [List.length_map, allEntries_length, ← sum_nth (fun i => Check.Wide.takes P i * (line P i).form.products.val.length)] at this
  refine ⟨⟨by rw [en], hp.small, ext_getD (by simp [hp.length]) fun k hk => ?_⟩, ⟨ly, by omega⟩, ⟨by simp [le, b], fun e m => ?_⟩, ⟨?_, by simp [f1]⟩,
    fun now => ?_⟩
  · have hk : k < deg P := by simpa [hp.length] using hk
    rw [rd_getD, elW_eq, getD_range_map, if_pos hk]; exact hp.each k hk
  · exact lw ▸ entries_ok hf (he ▸ List.mem_map_of_mem (f := view) m)
  · refine ext_getD (by simp [lo, f1]) fun k hk => ?_
    obtain rfl : k = 0 := by simp [lo, f1] at hk; omega
    rw [rd_getD, elW_eq, ho 0 (by omega)]
    simp [inAt, spot, a0, Parts.error, Parts.size, Parts.near, Parts.far, upto, Triple.error, SeedEngine.inner, Parts.laid]
  · have fl : (lines P f ω).filter (inSlot a) = lines P f ω := List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (all l hl)
    obtain ⟨x0, ex, ey⟩ := hx b
    obtain ⟨e1, e2⟩ := lanes_eq he hw now
    simp only [b, if_false, decide_false] at hz ⊢
    refine ⟨x0, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [claimIn, fl, elW_eq, ex]
    · simp only [claimIn, fl, elW_eq, ey]
    · rw [claim_z, elW_eq, hz, inAt, inAll]
      exact congrArg (fun l : List _ => -l.sum) (List.map_congr_left fun l hl => by simp [spot, a0, all l hl])
    · simp only [claimIn, fl, e1]
    · simp only [claimIn, fl, e2]

omit L in
theorem batch_raw (A : Plain I w val) (hw : w ≤ 64) (hn : N.val ≤ w) (ring : f.ring = .L N) (ht : RowsThere P f s) {st t i} (without : U64)
    (g : Gives st t i) : check.ring.Side.batch I P f s st without ⦃ c st' =>
      Raw N val P f s c (drawL N.val t (Side.weights P f) i) ∧ Gives st' t (i + 32 * N.val * Side.weights P f) ⦄ := by
  have L := A.onL hn
  have root := root_L N.val
  have h1 := hf.ring.2.1
  have := hf.size.2
  rw [cap] at this
  have last := hf.last
  unfold check.ring.Side.batch check.ring.width
  simp only [ring, bind_tc_ok]
  refine spec_bind (small_spec _ hf.ring.2.2) fun e he => spec_bind (weights_spec w64' L h56 hf without g) ?_
  rintro ⟨⟨ws, starts⟩, st'⟩ ⟨lw, es, hws, g'⟩
  dsimp only at lw es hws g'
  refine spec_bind (powers_spec A w64' e he N h1 hn hw) fun pw ⟨lp, hp⟩ => ?_
  have hp : Powers (num (Lam N.val) val) (genL N.val) (zetaL (deg P) N.val) (deg P) e pw.val := ⟨he, (zetaL_spec (degree_deg P) h1).1, lp, hp⟩
  refine spec_bind (sums_spec w64' L h56 hf ht ws.deref starts.deref (ω := drawL N.val t (Side.weights P f) i) (by simpa using lw) (by simpa using es) (by simpa using hws))
    fun sums ⟨ls, sh, hs⟩ => spec_bind (entries_spec w64' hf starts.deref (by simpa using es)) fun en een => ?_
  refine spec_bind (star_entries_spec w64' hf) fun stars hst => spec_bind (room_new L) fun room hr => spec_bind (lend_vec sums) ?_
  rintro ⟨s0, back⟩ ⟨e0, hback⟩
  refine spec_bind (further_spec w64' L root s0 (by rw [e0]; omega) (by rw [e0]; omega) (e0 ▸ sh) room hr pw.deref (by simpa using hp)) ?_
  rintro ⟨others, s1, room1⟩ ⟨hr1, l1, e1, lo, ho⟩
  rw [e0] at l1 e1 lo ho
  refine spec_bind (zero_ev (x := genL N.val) L) fun a ha => spec_bind (vec_lend (back s1) 0#usize (by simp [hback]; omega)) ?_
  rintro ⟨u, bk⟩ ⟨hu, -⟩
  have hu : At sums.val 0 u := by rw [At, ← e1, ← hback]; exact hu
  refine spec_bind (total_spec' w64' L root u (sh u hu.mem) room1 hr1 pw.deref (by simpa using hp)) ?_
  rintro ⟨a1, _, _⟩ ⟨-, ha1⟩
  refine spec_bind (minus_ev (x := genL N.val) L a a1) fun z hz => ?_
  rw [ha, ha1, zero_sub, ← hu.rd (summed _ _ _ _), hs 0 (by omega)] at hz
  refine spec_bind (add_ok w64' _ _ (by simp; omega)) fun _ _ => spec_bind (add_ok w64' _ _ (by simp; omega)) fun _ _ => ?_
  have ho : ∀ a < f.further.val.length, rd (inL N.val val) others.val a = _ := fun a ha => (ho a (by omega)).trans (hs _ (by omega))
  split
  · next el =>
    rw [el] at last
    exact (spec_ok _).2 ⟨⟨rfl, hp, lw, hws, een, hz, by dsimp only; omega, ho, by simp, rfl, fun b => absurd last b⟩, g'⟩
  · next p el =>
    obtain ⟨mask, place⟩ := p
    obtain ⟨v, ev', v0⟩ := ht.2 _ el
    obtain ⟨hm, ev2⟩ := List.getElem?_eq_some_iff.1 ev'
    simp only [uncurry_apply_pair]
    refine spec_bind (stars_spec w64' L hf ht _ hp starts.deref lw (by simpa using es) hws rfl rfl) fun c ⟨ec, lx, ex, ey⟩ => ?_
    have ly : c.x.val.length = c.y.val.length := by
      have a := congrArg List.length ex
      have b := congrArg List.length ey
      simp only [List.length_map, List.length_flatMap, star_len] at a b
      rw [a, b]
    unfold check.ring.last
    simp only [bind_assoc]
    refine spec_bind Batch.Proof.rule_last_mask fun _ _ => spec_bind (Batch.Proof.off_spec _ _) fun b eb => ?_
    simp only [eb, Bool.false_eq_true, if_false, bind_assoc]
    refine spec_bind (Batch.Proof.point_spec s mask hm) fun d hd => spec_bind (Batch.Proof.dataL_spec d) fun t ht' => ?_
    rw [hd, ev2, Batch.Proof.lsOf] at ht'
    refine spec_bind (slice_at t 0#usize (by simpa [ht'] using List.length_pos_iff.2 v0)) fun y hy => ?_
    refine read_lam (x := genL N.val) L y fun m0 hm0 => spec_bind (push_ok w64' _ m0 (by omega)) fun x' ex' => ?_
    refine spec_bind (zero_ev (x := genL N.val) L) fun a3 ha3 => spec_bind (push_ok w64' _ a3 (by omega)) fun y' ey' => ?_
    have shown : ((seen N.val P s).points mask.val).getD 0 0 = inL N.val val m0 := by
      simp only [seen, ev', rd_getD]
      rw [← ht', show rd (elL N.val) t.val 0 = _ from hy.rd _, elL_ev, inL, hm0]
    rw [ec]
    refine (spec_ok _).2 ⟨⟨rfl, hp, lw, hws, een, hz, by dsimp only; omega, ho, by simp [ex']; omega, by simp [ex', ey', ly],
      fun _ => ⟨by simp [ex'], ?_, ?_⟩⟩, g'⟩
    · simp only [ex', List.map_append, ex, el, Option.toList, List.map_cons, List.map_nil, shown]
    · simp only [ey', List.map_append, ey, el, Option.toList, List.map_cons, List.map_nil, show inL N.val val a3 = 0 from ha3]
omit L in
theorem batch_spec (A : Plain I w val) (hw : w ≤ 64) (hn : N.val ≤ w) (ring : f.ring = .L N) (ha : f.alone = false) (ht : RowsThere P f s) {st t i}
    (without : U64) (g : Gives st t i) : check.ring.Side.batch I P f s st without ⦃ c st' =>
      Carries N.val P f val 0 c (Side.batch P f (seen N.val P s) t i) ∧ Gives st' t (i + 32 * N.val * Side.weights P f) ⦄ :=
  spec_mono (batch_raw w64' h56 hf A hw hn ring ht without g) fun _ h => ⟨carries_of hf ha ht h.1, h.2⟩

end Refine.SeedEngine.Polys.Ring
