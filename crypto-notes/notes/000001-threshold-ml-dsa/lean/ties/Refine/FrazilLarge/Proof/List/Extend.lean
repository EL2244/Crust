import Refine.FrazilLarge.Proof.List.Steps
import Refine.FrazilLarge.Proof.List.Point
/-! # Points through known points -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Finset Refine.LargeEngine.Proof

theorem point_eq : view.POINT = 64#usize := by unfold view.POINT; rfl
section
variable {T : Type} (s : Slice T) (v : alloc.vec.Vec T) (a : Usize)
theorem from_spec (h : a.val ≤ s.val.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩
    ⦃ r => r.val = s.val.drop a.val ⦄ := spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s h) fun _ h => h.1
theorem to_spec (h : a.val ≤ s.val.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨a⟩
    ⦃ r => r.val = s.val.take a.val ⦄ := spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨a⟩ s h) fun _ h => h.1
theorem vec_from_spec (h : a.val ≤ v.val.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩
    ⦃ r => r.val = v.val.drop a.val ⦄ := spec_mono (alloc.vec.Vec.index_RangeFrom_spec v ⟨a⟩ h) fun _ h => h.1
theorem vec_to_spec (h : a.val ≤ v.val.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨a⟩
    ⦃ r => r.val = v.val.take a.val ⦄ := spec_mono (alloc.vec.Vec.index_RangeTo_spec v ⟨a⟩ h) fun _ h => h.1
end
theorem zip_sum {R : Type} [CommRing R] : ∀ a b : List R, a.length = b.length →
    (List.zipWith (· * ·) a b).sum = ∑ k ∈ range a.length, a.getD k 0 * b.getD k 0
  | [], [], _ => by simp
  | x :: a, y :: b, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, zip_sum a b (by simpa using h), List.length_cons, sum_range_succ', add_comm]; rfl
theorem pointOf_take (b : Bytes) {m : ℕ} (h : 64 ≤ m) : pointOf (b.take m) = pointOf b := elem_congr fun c hc => by
  have : c < 8 := hc
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]
/-- Block number β of 64 bytes. -/
def block (l : List U8) (β : ℕ) : Bytes := ((bytes l).drop (64 * β)).take 64
theorem block_set (l y : List U8) (β : ℕ) (hy : y.length = 64) (h : 64 * β + 64 ≤ l.length) (γ : ℕ) :
    block (l.setSlice! (64 * β) ((l.drop (64 * β)).setSlice! 0 y)) γ = if γ = β then bytes y else block l γ := by
  have get (j : ℕ) : (l.setSlice! (64 * β) ((l.drop (64 * β)).setSlice! 0 y))[j]? = if 64 * β ≤ j ∧ j < 64 * β + 64 then y[j - 64 * β]? else l[j]? := by
    by_cases a : j < 64 * β
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ a, if_neg (by omega)]
    by_cases b : j < l.length
    · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp; omega, b⟩]
      split
      · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]; rfl
      · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega), List.getElem?_drop]; congr 1; omega
    · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  refine List.ext_getElem? fun j => ?_
  simp only [block, bytes, List.getElem?_take, List.getElem?_drop, List.getElem?_map, get]
  split <;> split <;> rename_i a b
  · rw [if_pos (by omega), List.getElem?_map]; congr 2; omega
  · rw [if_neg (by omega), List.getElem?_take, if_pos a, List.getElem?_drop, List.getElem?_map]
  · rw [List.getElem?_eq_none (by simp; omega)]
  · rw [List.getElem?_take, if_neg a]
theorem blocks_flat (l : List U8) (a n : ℕ) : ((bytes l).drop (64 * a)).take (64 * n) = (List.range n).flatMap fun i => block l (a + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ← ih, Nat.mul_succ, List.take_add, List.drop_drop, List.flatMap_singleton, block, Nat.mul_add]

variable [G : Given]
theorem take_point_spec (b : Slice U8) (h : 64 ≤ b.val.length) : view.take_point b ⦃ r => pointIn r = pointOf (bytes b.val) ⦄ :=
  (G.points G.words).2.2.2.1 b h
theorem combine_spec {nodes targets : List (Pt .Wide)} {w : List Element} (hw : AreElems .Wide w (weightTable nodes targets)) {r : ℕ}
    (hr : r < targets.length) (s x : Slice Element) (hs : s.val = (w.drop (nodes.length * r)).take nodes.length) (hx : x.val.length = nodes.length) :
    view.combine s x ⦃ y => pointIn y = through nodes (x.val.map pointIn) (targets.getD r 0) ⦄ := by
  have e : w.map pointIn = weightTable nodes targets :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (hw.imp fun _ _ => pointIn_eq)
  have lw : nodes.length * r + nodes.length ≤ w.length := by
    rw [hw.length_eq, weightTable_length, ← Nat.mul_succ, mul_comm]; exact Nat.mul_le_mul_right _ hr
  have ls : s.val.length = nodes.length := by rw [hs, List.length_take, List.length_drop]; omega
  refine spec_mono ((G.points G.words).2.2.2.2.2 s x (by omega)) fun y hy => ?_
  rw [hy, zip_sum _ _ (by simp; omega), List.length_map, ls]
  refine sum_congr rfl fun k hk => ?_
  rw [← weightTable_at nodes targets hr (mem_range.1 hk), ← e, hs, List.map_take, List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos (mem_range.1 hk), List.getElem?_drop, mul_comm r, List.getD_eq_getElem?_getD (l := w.map pointIn)]

theorem known_spec (x : Slice Element) (b : Slice U8) (each i : Usize) {n : ℕ} (he : each.val = 64 * n) (hi : i.val < n) (hn : n ≤ 16)
    (h1 : 1 ≤ x.val.length) (hx : x.val.length ≤ 100) (hb : 64 * n * (x.val.length - 1) ≤ b.val.length) :
    list.extend_loop0_loop0 ⟨1#usize, x.len⟩ x b each i ⦃ r => r.val.map pointIn = pointIn x.val[0] ::
      (List.range (x.val.length - 1)).map fun k => pointNo (((bytes b.val).drop (64 * n * k)).take (64 * n)) i.val ⦄ := by
  have := umax
  unfold list.extend_loop0_loop0
  refine index_loop _ (fun k (r : Slice Element) => 1 ≤ k ∧ r.val.length = x.val.length ∧ r.val[0]! = x.val[0] ∧ ∀ j, j + 1 < k →
    pointIn r.val[j + 1]! = pointNo (((bytes b.val).drop (64 * n * j)).take (64 * n)) i.val) _ _ _ _ (by simpa using h1)
    ⟨by simp, rfl, getElem!_pos x.val 0 h1, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h0, h2, h3, h4⟩
    have hk : k.val < x.val.length := by simpa using hk
    have room : 64 * n * (k.val - 1 + 1) ≤ 64 * n * (x.val.length - 1) := Nat.mul_le_mul_left _ (by omega)
    have top : 64 * n * (x.val.length - 1) ≤ 64 * 16 * 100 := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_succ] at room
    simp only [list.extend_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, point_eq]
    step as ⟨i1, e1, _⟩
    refine spec_bind (Usize.mul_spec (by rw [he, e1]; omega)) fun i2 e2 => ?_
    rw [he, e1] at e2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s, es, _⟩
    refine spec_bind (take_point_spec s (by rw [es, List.length_drop]; omega)) fun a ha => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, by omega, by simp [er, h2], ?_, fun j hj => ?_⟩ <;> simp only [er, Slice.set_val_eq]
    · rw [set_ne! _ _ (by omega), h3]
    · by_cases c : j + 1 = k.val
      · rw [c, set_self! _ _ (by omega), ha, es, bytes_drop, pointNo, List.drop_take, pointOf_take _ (by omega), List.drop_drop]
        congr 2
        rw [e4, e2, e3, ← c]; simp
      · rw [set_ne! _ _ (Ne.symm c)]; exact h4 j (by omega)
  · rintro it it' r e ⟨-, h2, h3, h4⟩
    simp only [list.extend_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp; omega) fun j j1 j2 => ?_⟩
    have j1 : j < r.val.length := by simpa using j1
    rw [List.getElem_map, ← getElem!_pos r.val j j1]
    cases j with
    | zero => rw [h3]; rfl
    | succ j => rw [h4 j (by simp; omega)]; simp

theorem further_spec {nodes targets : List (Pt .Wide)} (w x : Slice Element) (rest : Slice U8) (m known each i : Usize) {n : ℕ}
    (hw : AreElems .Wide w.val (weightTable nodes targets)) (hx : x.val.length = nodes.length) (hk : known.val = nodes.length)
    (hm : m.val = targets.length) (h1 : 1 ≤ m.val) (h100 : m.val ≤ 100) (k100 : known.val ≤ 100) (he : each.val = 64 * n) (hi : i.val < n) (hn : n ≤ 16)
    (hr : rest.val.length = 64 * n * targets.length) : list.extend_loop0_loop1 ⟨1#usize, m⟩ w x rest known each i ⦃ r =>
      r.val.length = rest.val.length ∧ (∀ β, β % n ≠ i.val → block r.val β = block rest.val β) ∧ ∀ k, 1 ≤ k → k < targets.length →
        block r.val (n * k + i.val) = pointBytes (through nodes (x.val.map pointIn) (targets.getD k 0)) ⦄ := by
  have := umax
  have lw : w.val.length = m.val * known.val := by rw [hw.length_eq, weightTable_length, hm, hk]
  unfold list.extend_loop0_loop1
  refine index_loop _ (fun j (r : Slice U8) => r.val.length = rest.val.length ∧ (∀ β, β % n ≠ i.val → block r.val β = block rest.val β) ∧
    ∀ k, 1 ≤ k → k < j → block r.val (n * k + i.val) = pointBytes (through nodes (x.val.map pointIn) (targets.getD k 0))) _ _ _ _
    (by simpa using h1) ⟨rfl, fun _ _ => rfl, fun k a b => by simp at b; omega⟩ ?_ ?_
  · rintro k it it' r lt e ⟨h2, h3, h4⟩
    have r1 : known.val * (k.val + 1) ≤ known.val * m.val := Nat.mul_le_mul_left _ lt
    have r2 : known.val * m.val ≤ 100 * 100 := Nat.mul_le_mul k100 h100
    have r3 : 64 * n * (k.val + 1) ≤ 64 * n * m.val := Nat.mul_le_mul_left _ lt
    have r4 : 64 * n * m.val ≤ 64 * 16 * 100 := Nat.mul_le_mul (by omega) h100
    rw [Nat.mul_succ] at r1 r3
    rw [mul_comm] at lw
    rw [← hm] at hr
    simp only [list.extend_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, point_eq]
    step as ⟨i1, e1⟩
    refine spec_bind (from_spec w i1 (by omega)) fun s es => spec_bind (to_spec s known (by rw [es, List.length_drop]; omega)) fun s1 es1 => ?_
    refine spec_bind (combine_spec hw (r := k.val) (by omega) s1 x (by rw [es1, es, e1, hk]) hx) fun y hy => ?_
    refine spec_bind (Usize.mul_spec (by rw [he]; omega)) fun i2 e2 => ?_
    rw [he] at e2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4 : i4.val = 64 * (n * k.val + i.val) := by rw [e4, e2, e3]; ring
    step as ⟨s2, back, f1, f2, f3⟩
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨64#usize⟩ s2
      (show 64 ≤ s2.val.length by rw [f1, List.length_drop]; omega)) ?_
    rintro ⟨s3, back'⟩ ⟨-, g2, g3⟩
    dsimp only at g2 g3
    refine spec_bind ((G.points G.words).2.2.1 y).2.2 fun a ha => ?_
    step as ⟨s5, e5⟩
    have v : (back (back' s5)).val = r.val.setSlice! (64 * (n * k.val + i.val)) ((r.val.drop (64 * (n * k.val + i.val))).setSlice! 0 a.val) := by
      rw [f3, g3, f1, e5, e4, to_slice_val]
    have set := block_set r.val a.val (n * k.val + i.val) (by simp) (by omega)
    refine ⟨_, rfl, by rw [v, List.length_setSlice!, h2], fun β hβ => ?_, fun j j1 j2 => ?_⟩ <;> rw [v, set]
    · rw [if_neg (fun c => hβ (by rw [c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi])), h3 β hβ]
    · by_cases c : j = k.val
      · rw [c, if_pos rfl, ha, hy]
      · rw [if_neg (fun d => c (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel d))), h4 j j1 (by omega)]
  · rintro it it' r e h
    simp only [list.extend_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩

theorem extend_points {nodes targets : List (Pt .Wide)} (w : Slice Element) (own b : Slice U8) (n : Usize) (x : Slice Element)
    (values : alloc.vec.Vec U8) (rest : Slice U8) (hw : AreElems .Wide w.val (weightTable nodes targets)) (hx : x.val.length = nodes.length)
    (k1 : 1 ≤ nodes.length) (k100 : nodes.length ≤ 100) (t1 : 1 ≤ targets.length) (t100 : targets.length ≤ 100) (hn : n.val ≤ 16)
    (ho : own.val.length = 64 * n.val) (hb : 64 * n.val * (nodes.length - 1) ≤ b.val.length) (hv : values.val = [])
    (hr : rest.val.length = 64 * n.val * targets.length) :
    let value (i : ℕ) := through nodes (pointNo (bytes own.val) i ::
      (List.range (nodes.length - 1)).map fun k => pointNo (((bytes b.val).drop (64 * n.val * k)).take (64 * n.val)) i)
    list.extend w (own, b, n) x values rest ⦃ _ v r =>
      bytes v.val = (List.range n.val).flatMap (fun i => le 8 (traceOf (value i (targets.getD 0 0)))) ∧ r.val.length = rest.val.length ∧
      ∀ k, 1 ≤ k → k < targets.length → ((bytes r.val).drop (64 * n.val * k)).take (64 * n.val) =
        (List.range n.val).flatMap fun i => pointBytes (value i (targets.getD k 0)) ⦄ := by
  intro value
  have := umax
  have lw : w.val.length = targets.length * nodes.length := by rw [hw.length_eq, weightTable_length]
  have lek : nodes.length ≤ w.val.length := lw ▸ Nat.le_mul_of_pos_left _ t1
  unfold list.extend list.extend_loop0
  simp only [uncurry_apply_pair, point_eq]
  step as ⟨each, he⟩
  refine index_loop _ (fun j (y : Slice Element × alloc.vec.Vec U8 × Slice U8) => y.1.val.length = nodes.length ∧
    bytes y.2.1.val = (List.range j).flatMap (fun i => le 8 (traceOf (value i (targets.getD 0 0)))) ∧ y.2.2.val.length = rest.val.length ∧
    ∀ i < j, ∀ k, 1 ≤ k → k < targets.length → block y.2.2.val (n.val * k + i) = pointBytes (value i (targets.getD k 0))) _ _ _ _ (by simp)
    ⟨hx, by simp [hv], rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, v, r⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lv := congrArg List.length h2
    rw [flat_length (n := 8) fun _ _ => le_length .., bytes_length, List.length_range] at lv
    simp only [list.extend_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, point_eq]
    step as ⟨i1, e1⟩
    step as ⟨s, es, _⟩
    refine spec_bind (take_point_spec s (by rw [es, List.length_drop]; omega)) fun a ha => ?_
    step as ⟨y1, ey⟩
    have l1 : y1.val.length = nodes.length := by simp [ey, h1]
    rw [show x.len = y1.len from UScalar.eq_of_val_eq (by simp [l1, hx])]
    refine spec_bind (known_spec y1 b each i (by omega) hi hn (by omega) (by omega) (l1 ▸ hb)) fun y2 hy => ?_
    have l2 : y2.val.length = nodes.length := by have := congrArg List.length hy; simp at this; omega
    have ev : through nodes (y2.val.map pointIn) = value i.val := by
      rw [hy, show y1.val[0] = a by simp [ey], l1, ha, es, bytes_drop, e1]; rfl
    step as ⟨s2, es2, _⟩
    refine spec_bind (combine_spec hw (r := 0) t1 s2 y2 (by rw [es2]; simp [List.slice, l1]) l2) fun z hz => ?_
    refine spec_bind ((G.points G.words).2.2.1 z).2.1 fun tr ht => spec_bind (extend_spec _ _ (by simp; omega)) fun v' hv' => ?_
    step as ⟨m, hm⟩
    have hm : m.val = targets.length := by rw [hm]; simp [lw, l1, Nat.mul_div_cancel _ k1]
    refine spec_bind (further_spec w y2 r m y1.len each i (n := n.val) hw l2 (by simp [l1]) hm (by omega) (by omega) (by simp; omega) (by omega) hi hn
      (h3.trans hr)) fun r' ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, l2, ?_, g1.trans h3, fun j hj k k1 k2 => ?_⟩
    · rw [hv', bytes_append, h2, to_slice_val, u64_to_le, ht, hz, ev, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · by_cases c : j = i.val
      · rw [c, ← ev]; exact g3 k k1 k2
      · exact (g2 _ (by rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])).trans (h4 j (by omega) k k1 k2)
  · rintro it it' ⟨y, v, r⟩ e ⟨-, h2, h3, h4⟩
    simp only [list.extend_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h2, h3, fun k k1 k2 => ?_⟩
    rw [Nat.mul_assoc, blocks_flat]
    exact List.flatMap_congr fun i hi => h4 i (List.mem_range.1 hi) k k1 k2

end Refine.FrazilLarge.Lists
