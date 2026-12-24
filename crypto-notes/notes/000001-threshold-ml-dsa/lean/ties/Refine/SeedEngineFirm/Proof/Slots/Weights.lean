import Refine.SeedEngineFirm.Proof.Slots.Laws
import Refine.SeedEngine.Proof.Check.BatchMath
/-! # The weights of the rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test} {s : store.Store} {x : Mem}

theorem order_length : (order t).length = t.small.val.length + t.whole.val.length := by simp [order]
theorem order_small {k : ℕ} (h : k < t.small.val.length) : (order t)[k]! = (t.small.val[k]).val := by
  rw [getElem!_pos (order t) k (by rw [order_length]; omega)]
  simp [order, nats, List.getElem_append_left, h]
theorem order_whole {k : ℕ} (h : k < t.whole.val.length) : (order t)[t.small.val.length + k]! = (t.whole.val[k]).val := by
  rw [getElem!_pos (order t) _ (by rw [order_length]; omega)]
  simp [order, nats, List.getElem_append_right]
theorem order_mem {k : ℕ} (h : k < (order t).length) : (order t)[k]! ∈ order t := by
  rw [getElem!_pos (order t) k h]; exact List.getElem_mem h
theorem small_mem {k : ℕ} (h : k < t.small.val.length) : (order t)[k]! ∈ nats t.small.val := by
  rw [order_small h]; exact List.mem_map_of_mem (List.getElem_mem h)
theorem whole_mem {k : ℕ} (h : k < t.whole.val.length) : (order t)[t.small.val.length + k]! ∈ nats t.whole.val := by
  rw [order_whole h]; exact List.mem_map_of_mem (List.getElem_mem h)
theorem before_succ (k : ℕ) : before C P t (k + 1) = before C P t k + takesAt C P t k := by
  rw [before, List.range_succ, List.map_append, List.sum_append]; simp [before]
theorem before_le {k n : ℕ} (h : k ≤ n) : before C P t k ≤ before C P t n := sum_range_le _ h
theorem takes_small {k : ℕ} (h : k < t.small.val.length) : takesAt C P t k = (line P (order t)[k]!).dot.elim
    (upto (line P (order t)[k]!).count.val C.pack) fun d => (asRead d C.pack).rows.val * d.outer.val := by
  simp only [takesAt, ringAt, if_pos h, Check.takes, Field.on, if_true]
theorem takes_whole (ht : TestOk C P t) (ne : C.small ≠ C.whole) {k : ℕ} (h : k < t.whole.val.length) :
    takesAt C P t (t.small.val.length + k) = (line P (order t)[t.small.val.length + k]!).count.val := by
  obtain ⟨-, r, d, -⟩ := ht.whole _ (whole_mem h)
  rw [takesAt, ringAt, if_neg (by omega), Check.takes, d, Option.elim_none, if_neg (r ▸ ne.symm)]
theorem rows_le {L : Line} {d} (h : LineOk P L) (e : L.dot = some d) (g : ℕ) : (asRead d g).rows.val * d.outer.val ≤ L.count.val := by
  obtain ⟨k, -, c, -⟩ := h.2.1 d e
  have a := k.2.1.sizes
  rw [c]
  refine Nat.mul_le_mul_right _ ((read_facts d g).2.2.1.trans (max_le ?_ ?_))
  exacts [Nat.le_mul_of_pos_right _ a.2.2.1.1, Nat.le_mul_of_pos_left _ a.2.1.1]
theorem takes_le (ht : TestOk C P t) (p0 : 0 < C.pack) {k : ℕ} (h : k < (order t).length) :
    takesAt C P t k ≤ (line P (order t)[k]!).count.val := by
  have pk : (ringAt C P t k).pack = C.pack := by unfold ringAt; split <;> rfl
  unfold takesAt Check.takes
  cases e : (line P (order t)[k]!).dot with
  | none => simp only [Option.elim_none, pk]; split; exacts [upto_le _ p0, le_rfl]
  | some d => exact rows_le (ht.lines _ (order_mem h)) e _
theorem map_order {α : Type} (g : ℕ → α) : (List.range (order t).length).map (fun k => g (order t)[k]!) = (order t).map g :=
  List.ext_getElem (by simp) fun k h _ => by
    simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos (order t) k (by simpa using h)]
theorem before_lt (ht : TestOk C P t) (p0 : 0 < C.pack) : before C P t (order t).length < cap := by
  refine lt_of_le_of_lt ?_ ht.size
  rw [← map_order]
  exact List.sum_le_sum fun k m => (takes_le ht p0 (List.mem_range.1 m)).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
theorem order_lt (ht : TestOk C P t) : (order t).length < cap := by
  refine lt_of_le_of_lt ?_ ht.size
  rw [← List.length_map (f := fun _ => 1), ← mul_one (List.length _)]
  simp only [List.length_map, mul_one]
  have : ((order t).map fun _ => 1).sum = (order t).length := by simp
  rw [← this]
  exact List.sum_le_sum fun i m => (Nat.mul_pos (ht.lines i m).1 (Nat.succ_pos _)).trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

/-- The weights of the first k lines, from the drawn ones. -/
def scaled (C : Field R T) (P : Plan) (t : Test) (w : List R) (k : ℕ) : List R := (List.range k).flatMap fun j =>
  ((w.drop (before C P t j)).take (takesAt C P t j)).map (· * C.shift (line P (order t)[j]!).ring)
theorem scaled_succ (w : List R) (k : ℕ) : scaled C P t w (k + 1) = scaled C P t w k ++
    ((w.drop (before C P t k)).take (takesAt C P t k)).map (· * C.shift (line P (order t)[k]!).ring) := by
  simp [scaled, List.range_succ]
theorem scaled_length {w : List R} {n : ℕ} (h : w.length = before C P t n) : ∀ k ≤ n, (scaled C P t w k).length = before C P t k
  | 0, _ => rfl
  | k + 1, hk => by
    have := before_le (C := C) (P := P) (t := t) hk
    rw [before_succ] at this
    rw [scaled_succ, List.length_append, scaled_length h k (by omega), before_succ]; simp; omega
theorem scaled_prefix (w : List R) {k n : ℕ} (h : k ≤ n) : scaled C P t w k <+: scaled C P t w n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [scaled_succ]; exact ih.trans (List.prefix_append ..)

variable {B : check.Big T}
theorem draw_spec (L : Laws C P B) (l : Line) (hl : C.narrow l.ring ∨ l.ring = C.whole) (n : Usize) {st τ i v j}
    (ws : alloc.vec.Vec T) {y} (hw : Are C.good C.el ws.val y) (h1 : n.val < cap) (h2 : ws.val.length < cap) (g : Gives st τ i)
    (e : C.draw τ n.val i = some (v, j)) (without : U64) : check.slots.draw B l n C.whole st without ws ⦃ st' r =>
      Are C.good C.el r.val (y ++ v.map (· * C.shift l.ring)) ∧ Gives st' τ j ⦄ := by
  have hc := cap_eq
  have lv := (L.whole.draws τ n.val 0 i v j e).1
  unfold check.slots.draw
  refine spec_bind (L.whole.draw st τ i n ws v j (by omega) (by omega) g e) ?_
  rintro ⟨st', u⟩ ⟨⟨a, ea, ha⟩, g'⟩
  step with row_weights
  simp only [lift, bind_tc_ok, rule.off, Bool.false_eq_true, if_false]
  refine spec_bind (tail_mut u ws.len (by simp [ea])) ?_
  rintro ⟨p, back⟩ ⟨ep, hb⟩
  have ep : p.val = a := by simpa [ea] using ep
  refine spec_bind (L.lower p l.ring hl (ep ▸ ha.1) (by rw [ep, ha.length]; omega)) fun q hq => (spec_ok _).2 ⟨?_, g'⟩
  rw [ep, ha.2] at hq
  rw [hb q (by rw [hq.length]; simp [ea, ha.length])]
  simpa [ea] using hw.append hq

theorem weights_spec (W : Words64) (L : Laws C P B) (ht : TestOk C P t) {st τ i w j} (g : Gives st τ i)
    (e : weights C P t τ i = some (w, j)) (without : U64) : check.slots.weights B P t st without ⦃ r st' =>
      Are C.good C.el r.1.val w ∧ nats r.2.val = (List.range (order t).length).map (before C P t) ∧ Gives st' τ j ⦄ := by
  have um := umax W
  have hc := cap_eq
  obtain ⟨⟨pk, epk, vpk⟩, p0, -⟩ := L.pack
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨⟨v, j'⟩, e, k⟩ := e
  obtain ⟨rfl, rfl⟩ : scaled C P t v (order t).length = w ∧ j' = j := by simpa [scaled] using k
  have bl := before_lt ht p0
  have ol := order_lt ht
  have vl : v.length = before C P t (order t).length := (L.whole.draws τ _ 0 i v j' e).1
  let I (k : ℕ) (c : mldsa.keccak.Stream) (ws : alloc.vec.Vec T) (ss : alloc.vec.Vec Usize) : Prop := ∃ p, Gives c τ p ∧
    C.draw τ (before C P t (order t).length - before C P t k) p = some (v.drop (before C P t k), j') ∧
    Are C.good C.el ws.val (scaled C P t v k) ∧ nats ss.val = (List.range k).map (before C P t)
  have turn : ∀ k < (order t).length, ∀ c ws ss, I k c ws ss → ss.val.length = k ∧ ∀ (m : Usize) (ss' : alloc.vec.Vec Usize),
      m.val = takesAt C P t k → ss'.val = ss.val ++ [ws.len] → C.narrow (line P (order t)[k]!).ring ∨ (line P (order t)[k]!).ring = C.whole →
      check.slots.draw B (line P (order t)[k]!) m t.ring c without ws ⦃ c' ws' => I (k + 1) c' ws' ss' ⦄ := by
    rintro k hk c ws ss ⟨p, gp, dp, ap, sp⟩
    have s1 := before_succ (C := C) (P := P) (t := t) k
    have s2 := before_le (C := C) (P := P) (t := t) (show k + 1 ≤ _ from hk)
    have lw : ws.val.length = before C P t k := by rw [ap.length, scaled_length vl k hk.le]
    refine ⟨by rw [← nats_length, sp]; simp, fun m ss' hm es hr => ?_⟩
    rw [show before C P t (order t).length - before C P t k = takesAt C P t k + (before C P t (order t).length - before C P t (k + 1)) by omega] at dp
    obtain ⟨-, p', d1, d2⟩ := L.whole.draws _ _ _ _ _ _ dp
    rw [List.drop_drop, ← s1] at d2
    rw [ht.ring]
    refine spec_mono (draw_spec L _ hr m ws ap (by omega) (by omega) gp (hm ▸ d1) without) ?_
    rintro ⟨c', ws'⟩ ⟨a, g'⟩
    exact ⟨p', g', d2, by rw [scaled_succ, ← hm]; exact a, by rw [es, List.range_succ, List.map_append, ← sp]; simp [nats, lw]⟩
  rw [order_length] at turn ol
  unfold check.slots.weights check.slots.weights_loop0 check.slots.weights_loop1
  refine spec_bind (index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec T × alloc.vec.Vec Usize) => I k r.1 r.2.1 r.2.2)
    (fun r => r.1 = P ∧ I t.small.val.length r.2.1 r.2.2.1 r.2.2.2) _ _ _ (by simp)
    ⟨i, g, by simpa [before] using e, by simpa [scaled] using are_nil, by simp [nats]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c, ws, ss⟩ hk ek h
    have hk : k.val < t.small.val.length := by simpa using hk
    obtain ⟨ls, go⟩ := turn k.val (by omega) c ws ss h
    obtain ⟨lt, nr, -⟩ := ht.small _ (small_mem hk)
    simp only [check.slots.weights_loop0.body, ek, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[k.val]! := by rw [order_small hk, ea]
    step with line_at a (ea' ▸ lt) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    step as ⟨ss', es⟩
    simp only [epk, bind_tc_ok]
    have ok := ht.lines _ (order_mem (by rw [order_length]; omega : k.val < _))
    refine spec_bind (Pₘ := fun m => m.val = takesAt C P t k.val) ?_ fun m em => spec_bind (go m ss' em es (.inl nr)) ?_
    · rw [takes_small hk]
      cases d : (line P (order t)[k.val]!).dot with
      | none => exact spec_mono (groups_spec _ pk d (by omega)) fun m hm => by rw [hm, vpk]; rfl
      | some d' =>
        have := rows_le ok d C.pack
        have := (line P (order t)[k.val]!).count.hBounds
        simp only [Line.groups, d]
        refine spec_bind (Dots.checked_read W d' pk (ok.2.1 d' d).1.2.1.sizes.2.2.1.2) ?_
        rintro ⟨_, _⟩ ⟨rfl, -⟩
        rw [vpk]
        exact spec_mono (Usize.mul_spec (by scalar_tac)) fun _ h => h
    · rintro ⟨c', ws'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, h'⟩
  · rintro it it' ⟨c, ws, ss⟩ ek h
    simp only [check.slots.weights_loop0.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h⟩
  rintro ⟨_, c, ws, ss⟩ ⟨rfl, h⟩
  refine spec_bind (index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec T × alloc.vec.Vec Usize) =>
    I (t.small.val.length + k) r.1 r.2.1 r.2.2) (fun r => I (order t).length r.1 r.2.1 r.2.2) _ _ _ (by simp) h ?_ ?_) ?_
  · rintro k it it' ⟨c, ws, ss⟩ hk ek h
    have hk : k.val < t.whole.val.length := by simpa using hk
    obtain ⟨ls, go⟩ := turn _ (by omega) c ws ss h
    obtain ⟨lt, nr, -⟩ := ht.whole _ (whole_mem hk)
    simp only [check.slots.weights_loop1.body, ek, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[t.small.val.length + k.val]! := by rw [order_whole hk, ea]
    step with line_at a (ea' ▸ lt) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    step as ⟨ss', es⟩
    refine spec_bind (go _ ss' (takes_whole ht L.unshifted.1 hk).symm es (.inr nr)) ?_
    rintro ⟨c', ws'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, h'⟩
  · rintro it it' ⟨c, ws, ss⟩ ek h
    simp only [check.slots.weights_loop1.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [order_length] using h⟩
  rintro ⟨c, ws, ss⟩ ⟨p, gp, dp, ap, sp⟩
  rw [Nat.sub_self, L.whole.none] at dp
  obtain ⟨-, rfl⟩ : _ ∧ p = j' := by simpa using dp
  exact (spec_ok _).2 ⟨ap, sp, gp⟩

/-- The weights of a line lie in the list, and those of a small line are multiples of its factor. -/
theorem weights_facts (L : Laws C P B) (ht : TestOk C P t) {τ i w j} (e : weights C P t τ i = some (w, j)) :
    w.length = before C P t (order t).length ∧ w.length < cap ∧ ∀ k < (order t).length, before C P t k + takesAt C P t k ≤ w.length ∧
      ∀ g < takesAt C P t k, C.shift (line P (order t)[k]!).ring ∣ w.getD (before C P t k + g) 0 := by
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨⟨v, j'⟩, e, k⟩ := e
  obtain ⟨rfl, rfl⟩ : scaled C P t v (order t).length = w ∧ j' = j := by simpa [scaled] using k
  have vl : v.length = before C P t (order t).length := (L.whole.draws τ _ 0 i v j' e).1
  have l := scaled_length vl _ le_rfl
  refine ⟨l, l ▸ before_lt ht L.pack.2.1, fun k hk => ?_⟩
  have s2 := before_le (C := C) (P := P) (t := t) (show k + 1 ≤ _ from hk)
  rw [before_succ] at s2
  refine ⟨by omega, fun g hg => ?_⟩
  obtain ⟨r, er⟩ := scaled_prefix (C := C) (P := P) (t := t) v (show k + 1 ≤ _ from hk)
  have lk := scaled_length vl k hk.le
  rw [← er, scaled_succ, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), lk, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  exact Dvd.intro_left _ rfl

end Refine.SeedEngineFirm.Slots
