import Refine.SeedEngine.Proof.Check.BatchBase
import Refine.SeedEngine.Proof.Dots.Own
/-! # The lines of a ring and their weights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R} {al : Bool}
variable {P : Plan} {f : Folds} {B : check.Big T}

/-- The number of the first weight of line number k. -/
def start (C : Checks R) (P : Plan) (f : Folds) (k : ℕ) : ℕ := (((order f).take k).map (takes C P)).sum
/-- All weights. -/
def every (C : Checks R) (P : Plan) (f : Folds) : ℕ := ((order f).map (takes C P)).sum
theorem order_length : (order f).length = f.small.val.length + f.whole.val.length := by simp [order]
theorem order_small {k : ℕ} (h : k < f.small.val.length) : (order f)[k]! = (f.small.val[k]).val := by
  rw [getElem!_pos (order f) k (by rw [order_length]; omega)]
  simp [order, nats, List.getElem_append_left, h]
theorem order_whole {k : ℕ} (h : k < f.whole.val.length) : (order f)[f.small.val.length + k]! = (f.whole.val[k]).val := by
  rw [getElem!_pos (order f) _ (by rw [order_length]; omega)]
  simp [order, nats, List.getElem_append_right]
theorem order_mem {k : ℕ} (h : k < (order f).length) : (order f)[k]! ∈ order f := by
  rw [getElem!_pos (order f) k h]; exact List.getElem_mem h
theorem start_succ {k : ℕ} (h : k < (order f).length) : start C P f (k + 1) = start C P f k + takes C P (order f)[k]! := by
  rw [start, start, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, getElem!_pos (order f) k h]; simp
theorem start_le (k : ℕ) : start C P f k ≤ every C P f := by
  conv_rhs => rw [every, ← List.take_append_drop k (order f), List.map_append, List.sum_append]
  exact Nat.le_add_right ..
theorem start_end : start C P f (order f).length = every C P f := by rw [start, List.take_length, every]
theorem sum_le_sum' {α : Type} (l : List α) {a b : α → ℕ} (h : ∀ i ∈ l, a i ≤ b i) : (l.map a).sum ≤ (l.map b).sum := List.sum_le_sum h

theorem small_mem (hf : FoldsOk C P f) {i : ℕ} (h : i ∈ nats f.small.val) : i < P.lines.val.length ∧ (line P i).ring = C.small := by
  simpa [linesIn] using hf.small.subset h
theorem whole_mem (hf : FoldsOk C P f) {i : ℕ} (h : i ∈ nats f.whole.val) : i < P.lines.val.length ∧ (line P i).ring = C.whole := by
  simpa [linesIn] using hf.whole.subset h
theorem small_at (hf : FoldsOk C P f) {k : ℕ} (h : k < f.small.val.length) :
    (order f)[k]! < P.lines.val.length ∧ (line P (order f)[k]!).ring = C.small :=
  small_mem hf (by rw [order_small h]; exact List.mem_map_of_mem (List.getElem_mem h))
theorem whole_at (hf : FoldsOk C P f) {k : ℕ} (h : k < f.whole.val.length) : (order f)[f.small.val.length + k]! < P.lines.val.length ∧
    (line P (order f)[f.small.val.length + k]!).ring = C.whole :=
  whole_mem hf (by rw [order_whole h]; exact List.mem_map_of_mem (List.getElem_mem h))
theorem lines_le (hf : FoldsOk C P f) : f.small.val.length ≤ P.lines.val.length ∧ f.whole.val.length ≤ P.lines.val.length := by
  have a := hf.small.length_le
  have b := hf.whole.length_le
  rw [nats_length] at a b
  exact ⟨a.trans ((List.length_filter_le ..).trans (by simp)), b.trans ((List.length_filter_le ..).trans (by simp))⟩
theorem small_in (hf : All.FitsAs C P f al) {k : ℕ} (h : k < f.small.val.length) :
    (order f)[k]! < P.lines.val.length ∧ (line P (order f)[k]!).ring = C.small :=
  hf.small _ (by rw [order_small h]; exact List.mem_map_of_mem (List.getElem_mem h))
theorem whole_in (hf : All.FitsAs C P f al) {k : ℕ} (h : k < f.whole.val.length) : (order f)[f.small.val.length + k]! < P.lines.val.length ∧
    (line P (order f)[f.small.val.length + k]!).ring = C.whole :=
  hf.whole _ (by rw [order_whole h]; exact List.mem_map_of_mem (List.getElem_mem h))
theorem no_dot {n L} (h : All.LineFits C P n L) (r : L.ring = C.whole) (ne : C.small ≠ C.whole) : L.dot = none ∧ L.parts.val = [] :=
  ⟨Option.eq_none_iff_forall_not_mem.2 fun d m => ne ((h.1 d m).1.symm.trans r),
    List.eq_nil_iff_forall_not_mem.2 fun a m => ne ((h.2.1 a m).1.symm.trans r)⟩
theorem takes_whole {n i} (h : All.LineFits C P n (line P i)) (r : (line P i).ring = C.whole) (ne : C.small ≠ C.whole) :
    takes C P i = (line P i).count.val := by
  rw [takes, (no_dot h r ne).1, Option.elim_none, if_neg (r ▸ ne.symm)]
theorem read_facts (d : Dot) (g : ℕ) : (asRead d g).outer = d.outer ∧ (asRead d g).inner = d.inner ∧
    (asRead d g).rows.val ≤ max d.rows.val d.cols.val ∧ (asRead d g).rows.val * (asRead d g).cols.val = d.rows.val * d.cols.val := by
  unfold asRead
  split
  exacts [⟨rfl, rfl, le_max_right .., Nat.mul_comm ..⟩, ⟨rfl, rfl, le_max_left .., rfl⟩]
theorem rows_le {L d} (h : All.DotFits C P L d) : (asRead d C.pack).rows.val * d.outer.val ≤ L.count.val := by
  have a := h.sizes.1.sizes
  rw [h.sizes.2.2]
  refine Nat.mul_le_mul_right _ ?_
  unfold asRead
  split
  exacts [Nat.le_mul_of_pos_left _ a.2.1.1, Nat.le_mul_of_pos_right _ a.2.2.1.1]
theorem takes_le {n i} (h : All.LineFits C P n (line P i)) (p0 : 0 < C.pack) : takes C P i ≤ (line P i).count.val := by
  unfold takes
  cases e : (line P i).dot with
  | none =>
    rw [Option.elim_none]
    split
    exacts [upto_le _ p0, le_rfl]
  | some d => exact rows_le (h.1 d e).2
theorem every_lt (hf : All.FitsAs C P f al) (h : 0 < C.pack) : every C P f < cap :=
  (sum_le_sum' _ fun i m => (takes_le (hf.lines i m) h).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans_lt hf.size
theorem groups_at (W : Words64) {n L} (h : All.LineFits C P n L) (r : L.ring = C.small) (pk : Usize) (e : pk.val = C.pack) (p0 : 0 < C.pack) :
    Line.groups L pk ⦃ m => m.val = L.dot.elim (upto L.count.val C.pack) fun d => (asRead d C.pack).rows.val * d.outer.val ⦄ := by
  cases c : L.dot with
  | none => exact spec_mono (groups_spec L pk c (by omega)) fun m hm => by rw [hm, e]; rfl
  | some d =>
    have k := (h.1 d c).2
    have := rows_le k
    have := L.count.hBounds
    simp only [Line.groups, c]
    refine spec_bind (Dots.checked_read W d pk k.sizes.1.sizes.2.2.1.2) ?_
    rintro ⟨_, _⟩ ⟨rfl, -⟩
    rw [e]
    exact spec_mono (Usize.mul_spec (by scalar_tac)) fun _ h => h
theorem joined_at (W : Words64) {n i} (h : All.LineFits C P n (line P i)) : Line.joined (line P i) ⦃ m => m.val = joined P i ⦄ := by
  have := umax W
  unfold Line.joined Check.joined
  cases c : (line P i).dot with
  | none => simp
  | some d =>
    have a := (h.1 d c).2.sizes.1.sizes
    have := Nat.mul_le_mul a.2.2.2.2 a.1.2
    exact spec_mono (Usize.mul_spec (by omega)) fun _ h => h

theorem row_weights : rule.ROW_WEIGHTS ⦃ _ => True ⦄ := by unfold rule.ROW_WEIGHTS; step*
theorem last_mask : rule.LAST_MASK ⦃ _ => True ⦄ := by unfold rule.LAST_MASK; step*

theorem weights_spec (W : Words64) (h : BigLaws C good el B) (hf : All.FitsAs C P f al) {st t i w j}
    (g : Gives st t i) (e : C.draw t (every C P f) i = some (w, j)) (without : U64) :
    check.weights B P f st without ⦃ r st' => w.length = every C P f ∧ Are good el r.1.val w ∧
      nats r.2.val = (List.range (order f).length).map (start C P f) ∧ Gives st' t j ⦄ := by
  have um := umax W
  have hc := cap_eq
  have ll := hf.places.lengths
  obtain ⟨⟨pk, epk, vpk⟩, p0, -, ne⟩ := h.pack
  have el' := every_lt hf p0
  have wl : w.length = every C P f := (h.whole.draws t (every C P f) 0 i w j e).1
  unfold check.weights check.weights_loop
  step as ⟨n, hn⟩
  have hn' : n.val = (order f).length := by rw [order_length, hn]; simp
  refine spec_bind (index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec T × alloc.vec.Vec Usize) => ∃ p, Gives r.1 t p ∧
      C.draw t (every C P f - start C P f k) p = some (w.drop (start C P f k), j) ∧ Are good el r.2.1.val (w.take (start C P f k)) ∧
      nats r.2.2.val = (List.range k).map (start C P f))
    (fun r => Are good el r.2.1.val w ∧ nats r.2.2.val = (List.range (order f).length).map (start C P f) ∧ Gives r.1 t j) _ _ _ (by simp)
    ⟨i, g, by simpa [start] using e, by simpa [start] using are_nil, by simp [nats]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c, ws, ss⟩ hk ek ⟨p, gp, dp, ap, sp⟩
    dsimp only at gp dp ap sp
    have hk' : k.val < (order f).length := hn' ▸ hk
    have s1 := start_succ (C := C) (P := P) hk'
    have s2 := start_le (C := C) (P := P) (f := f) (k.val + 1)
    have lw : ws.val.length = start C P f k.val := by rw [ap.length, List.length_take]; omega
    have ls : ss.val.length = k.val := by rw [← nats_length, sp]; simp
    rw [show every C P f - start C P f k.val = takes C P (order f)[k.val]! + (every C P f - start C P f (k.val + 1)) by omega] at dp
    obtain ⟨-, p', d1, d2⟩ := h.whole.draws _ _ _ _ _ _ dp
    rw [List.drop_drop, ← s1] at d2
    have next : ∀ (m : Usize) (ss' : alloc.vec.Vec Usize), m.val = takes C P (order f)[k.val]! → ss'.val = ss.val ++ [ws.len] →
        B.WholeInst.draw_many c m ws ⦃ c' ws' => ∃ p, Gives c' t p ∧
          C.draw t (every C P f - start C P f (k.val + 1)) p = some (w.drop (start C P f (k.val + 1)), j) ∧
          Are good el ws'.val (w.take (start C P f (k.val + 1))) ∧ nats ss'.val = (List.range (k.val + 1)).map (start C P f) ⦄ := by
      intro m ss' hm es
      refine spec_mono (h.whole.draw c t p m ws _ _ (by omega) (by omega) gp (hm ▸ d1)) ?_
      rintro ⟨c', ws'⟩ ⟨⟨v, ev, av⟩, g'⟩
      refine ⟨p', g', d2, ?_, ?_⟩
      · rw [ev, s1, List.take_add]; exact ap.append (hm ▸ av)
      · rw [es, List.range_succ, List.map_append, ← sp]; simp [nats, lw]
    have lo := hf.lines _ (order_mem hk')
    simp only [check.weights_loop.body, ek, bind_tc_ok, uncurry_apply_pair]
    rw [order_length] at hk'
    by_cases sm : k.val < f.small.val.length
    · have sa := small_in hf sm
      have lt : k < alloc.vec.Vec.len f.small := by scalar_tac
      simp only [lt, if_true, bind_assoc, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, ea⟩
      have ea' : a.val = (order f)[k.val]! := by rw [order_small sm, ea]
      step with line_at a (ea' ▸ sa.1) as ⟨L, eL⟩
      rw [ea'] at eL
      step as ⟨ss', es⟩
      simp only [epk, bind_tc_ok]
      step with groups_at W (eL ▸ lo) (eL ▸ sa.2) pk vpk p0 as ⟨m, em⟩
      step with next m ss' (by rw [em, eL, takes, if_pos sa.2]) es as ⟨c', ws', r⟩
      step with row_weights
      step*
    · have wa := whole_in hf (k := k.val - f.small.val.length) (by omega)
      rw [show f.small.val.length + (k.val - f.small.val.length) = k.val by omega] at wa
      have lt : ¬ k < alloc.vec.Vec.len f.small := by scalar_tac
      simp only [lt, if_false, bind_assoc, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true]
      step as ⟨d, ed⟩
      step as ⟨a, ea⟩
      have ea' : a.val = (order f)[k.val]! := by
        have := order_whole (f := f) (k := d.val) (by scalar_tac)
        rw [show f.small.val.length + d.val = k.val by scalar_tac] at this
        rw [this, ea]
      step with line_at a (ea' ▸ wa.1) as ⟨L, eL⟩
      rw [ea'] at eL
      step as ⟨ss', es⟩
      step with next L.count ss' (by rw [takes_whole lo wa.2 ne, eL]) es as ⟨c', ws', r⟩
      step with row_weights
      step*
  · rintro it it' ⟨c, ws, ss⟩ ek ⟨p, gp, dp, ap, sp⟩
    simp only [check.weights_loop.body, ek, bind_tc_ok]
    rw [hn', start_end] at dp ap
    rw [hn'] at sp
    rw [Nat.sub_self, h.whole.none] at dp
    obtain rfl : p = j := by simpa using congrArg (Option.map Prod.snd) dp
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← wl, List.take_length] at ap, sp, gp⟩
  · rintro ⟨c, ws, ss⟩ ⟨a, b, c⟩
    exact (spec_ok _).2 ⟨wl, a, b, c⟩

end Refine.SeedEngine.Batch.Check.Proof
