import Refine.LargeEngine.Proof.Power.Reads
import Refine.SeedEngine.Proof.Small
/-! # Calls on elements of the tensor product and on sums -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {P : Parts Self ty}

theorem first_get {T : Type} {v : alloc.vec.Vec T} {s : T} (h : v.val = [s]) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v 0#usize ⦃ a => a = s ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v _ (by simp [h])) fun _ e => by simp [e, h]
theorem first_mut {T : Type} {v : alloc.vec.Vec T} {s : T} (h : v.val = [s]) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v 0#usize ⦃ a back => a = s ∧ ∀ t, (back t).val = [t] ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  exact spec_mono (alloc.vec.Vec.index_mut_usize_spec v _ (by simp [h])) fun ⟨_, _⟩ ⟨e, e'⟩ => ⟨by simp [e, h], fun t => by simp [e', h]⟩

namespace Kind
variable (K : Kind P ρ)
include K
theorem none_spec : (readPower ρ ty).ten P.none 0 := K.ten_iff.2 fun c _ => ev_zero (rd_none K.none c)
theorem room_spec : Form.room P ⦃ (readPower ρ ty).room ⦄ := spec_bind (room_new K.onR) fun _ h => (spec_ok _).2 h
theorem lane_spec (a f) (c : Usize) (ha : (readPower ρ ty).ten a f) (hc : c.val < coords ρ) :
    Form.lane P a c ⦃ r => (readPower ρ ty).one r (f c.val) ⦄ := by
  rw [K.coords] at hc
  rw [Form.lane, take_eq]
  refine spec_mono (take_spec K.onR a c) fun r h => K.one_iff.2 ?_
  rw [← K.ten_iff.1 ha _ hc]
  exact sm_congr fun i _ => by rw [h, Nat.mod_eq_of_lt hc]
theorem put_ten (a f) (c : Usize) (b y) (ha : (readPower ρ ty).ten a f) (hc : c.val < 8) (hb : ev (wd _) (ex ρ) b = y) :
    poly.eight.put P.I a c b ⦃ r => (readPower ρ ty).ten r (Function.update f c.val y) ⦄ := by
  rw [put_eq]
  refine spec_mono (put_spec (φ := wd (Chk ρ)) a c b) fun r h => K.ten_iff.2 fun l hl => ?_
  rw [ev_congr fun i _ => h l hl i, Nat.mod_eq_of_lt hc, Function.update_apply]
  split
  · exact hb
  · exact K.ten_iff.1 ha l hl
theorem set_lane_spec (a f) (c : Usize) (b y) (ha : (readPower ρ ty).ten a f) (hc : c.val < coords ρ) (hb : (readPower ρ ty).one b y) :
    Form.set_lane P a c b ⦃ r => (readPower ρ ty).ten r (Function.update f c.val y) ⦄ := K.put_ten a f c b y ha (K.coords ▸ hc) (K.one_iff.1 hb)
theorem ten_congr (a f g) (h : ∀ c < coords ρ, f c = g c) (ha : (readPower ρ ty).ten a f) : (readPower ρ ty).ten a g :=
  fun c hc => h c (K.coords ▸ hc) ▸ ha c hc
theorem sum_congr' (a f g) (h : ∀ c < coords ρ, f c = g c) (ha : (readPower ρ ty).sum a f) : (readPower ρ ty).sum a g :=
  ha.imp fun _ e => ⟨e.1, fun c hc => h c (K.coords ▸ hc) ▸ e.2 c hc⟩
theorem powers_spec : Form.powers P ⦃ r => (readPower ρ ty).ten r fun c => rootOf ρ ^ c ⦄ := by
  unfold Form.powers Form.powers_loop
  refine spec_bind (Refine.SeedEngine.Proof.inE_holds.1 16#usize) fun e he => spec_bind (K.powers e he) fun z ⟨lz, hz⟩ => ?_
  refine index_loop _ (fun k r => (readPower ρ ty).ten r fun c => if c < k then rootOf ρ ^ c else 0) _ _ _ _ (by simp)
    (K.ten_congr _ _ _ (fun c _ => by simp) K.none_spec) ?_ ?_
  · intro c it it' t hc e hI
    have hc : c.val < 8 := hc
    simp only [Form.powers_loop.body, e, bind_tc_ok]
    refine spec_bind (get_vec (ev (wd (Chk ρ)) (ex ρ)) z c (by omega)) fun a ha =>
      spec_bind (K.put_ten t _ c a _ hI hc (ha.trans (hz _ hc))) fun r hr => (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun d _ => ?_) hr⟩
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega | simp [*]
  · intro it it' t e hI
    simp only [Form.powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun c hc => if_pos (K.coords ▸ hc : c < 8)) hI⟩
theorem add_to_spec (a b f g) (ha : (readPower ρ ty).ten a f) (hb : (readPower ρ ty).ten b g) :
    Form.add_to P a b ⦃ r => (readPower ρ ty).ten r (f + g) ⦄ := by
  refine spec_mono (spec_all (n := 8) (P := fun l r => ev (cell (wd _) l) (ex ρ) r = (f + g) l) (by norm_num) fun l hl => ?_)
    fun _ h => K.ten_iff.2 h
  unfold Form.add_to Form.add_to_loop
  refine spec_mono (put_loop (cell (wd (Chk ρ)) l) (·.val) _ 0 (fun i => rd (cell (wd _) l) a.val i + rd (cell (wd _) l) b.val i) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' t _ hi e _ h
    simp only [Form.add_to_loop.body, e, bind_tc_ok]
    step with get_array (cell (wd (Chk ρ)) l) as ⟨u, hu⟩
    step with get_array (cell (wd (Chk ρ)) l) as ⟨v, hv⟩
    step with add_lanes K.onR as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw l hl, hu, hv, h _ (by omega)]⟩
  · intro it it' t e
    simp [Form.add_to_loop.body, e]
  · rw [ev_congr fun i hi => by rw [h.2, if_pos (by simpa using hi), Nat.sub_zero], sm_add, Pi.add_apply, ← K.ten_iff.1 ha l hl,
      ← K.ten_iff.1 hb l hl]; rfl
theorem shift_spec (a f) (t : Usize) (ha : (readPower ρ ty).ten a f) (ht : t.val < degreeOf ρ) :
    Form.shift P a t ⦃ r => (readPower ρ ty).ten r fun c => f c * ex ρ ^ t.val ⦄ := by
  rw [K.degree] at ht
  unfold Form.shift
  step with zero_lanes K.onR as ⟨z, hz⟩
  step as ⟨i, ei⟩
  step with range_array_mut as ⟨s, back, ls, _, hb⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (copy_spec _ _ _ (by simp; omega)) fun _ e => spec_mono (reduce_lanes K.onR K.root _) fun r h => K.ten_iff.2 fun c hc => ?_
  subst e
  rw [h c hc, ← K.ten_iff.1 ha c hc, mul_comm, ev, ev, ← sm_window (d := 512) (k := (256#usize).val) _ (show t.val + 256 ≤ 512 by omega)]
  exact sm_congr fun j _ => by
    rw [hb, Array.val_to_slice, rd_setSlice _ _ _ _ (by rw [len_array, len_array]; show t.val + 256 ≤ 512; omega), rd_repeat _ (hz c), len_array]
theorem sum_spec : Form.sum P ⦃ r => (readPower ρ ty).sum r 0 ⦄ := by
  unfold Form.sum
  refine spec_bind (zero_lanes K.onR) fun z hz => spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_array (clone_lanes K.onR) _)) fun v hv =>
    K.sum_iff.2 ⟨_, hv.1, fun c _ => ev_zero (rd_repeat _ (hz c))⟩
theorem add_lanewise_spec (s a b m e f g) (hs : (readPower ρ ty).sum s e) (ha : (readPower ρ ty).ten a f) (hb : (readPower ρ ty).ten b g)
    (hm : (readPower ρ ty).room m) : Form.add_lanewise P s a b m ⦃ r m' => (readPower ρ ty).sum r (e + f * g) ∧ (readPower ρ ty).room m' ⦄ := by
  obtain ⟨t, et, ht⟩ := K.sum_iff.1 hs
  refine spec_bind (first_mut et) ?_
  rintro ⟨_, back⟩ ⟨rfl, eb⟩
  refine spec_bind (room_add K.onR (ex ρ) _ hm _ a b) ?_
  rintro ⟨m', r⟩ ⟨hm', hr⟩
  exact (spec_ok _).2 ⟨K.sum_iff.2 ⟨r, eb r, fun c hc => by rw [hr c hc, ht c hc, K.ten_iff.1 ha c hc, K.ten_iff.1 hb c hc]; rfl⟩, hm'⟩
theorem copies_ev (t a x) (ha : (readPower ρ ty).one a x) : check.ring.copies P.I t a ⦃ r => ∀ l < 8, ev (cell (wd _) l) (ex ρ) r = x ⦄ :=
  spec_mono (copies_spec (φ := wd (Chk ρ)) t a) fun _ h l hl => (sm_congr (d := 256) (h l hl)).trans (K.one_iff.1 ha)
theorem add_scaled_by_spec (s a b m e x g) (hs : (readPower ρ ty).sum s e) (ha : (readPower ρ ty).one a x) (hb : (readPower ρ ty).ten b g)
    (hm : (readPower ρ ty).room m) : Form.add_scaled_by P s a b m ⦃ r m' => (readPower ρ ty).sum r (e + x • g) ∧ (readPower ρ ty).room m' ⦄ := by
  obtain ⟨t, et, ht⟩ := K.sum_iff.1 hs
  refine spec_bind (K.copies_ev _ a x ha) fun u hu => spec_bind (first_mut et) ?_
  rintro ⟨_, back⟩ ⟨rfl, eb⟩
  refine spec_bind (room_add K.onR (ex ρ) _ hm _ u b) ?_
  rintro ⟨m', r⟩ ⟨hm', hr⟩
  exact (spec_ok _).2 ⟨K.sum_iff.2 ⟨r, eb r, fun c hc => by rw [hr c hc, ht c hc, hu c hc, K.ten_iff.1 hb c hc]; rfl⟩, hm'⟩
theorem take_spec (s e) (hs : (readPower ρ ty).sum s e) : Form.take P s ⦃ r s' => (readPower ρ ty).ten r e ∧ (readPower ρ ty).sum s' 0 ⦄ := by
  obtain ⟨t, et, ht⟩ := K.sum_iff.1 hs
  refine spec_bind (first_get et) fun _ e => e ▸ spec_bind (reduce_lanes K.onR K.root t) fun r hr => spec_bind (first_mut et) ?_
  rintro ⟨_, back⟩ ⟨rfl, eb⟩
  refine spec_bind (full_mut _) ?_
  rintro ⟨u, back'⟩ ⟨eu, eb'⟩
  exact spec_bind (wipe_lanes K.onR u) fun w ⟨lw, hw⟩ => (spec_ok _).2 ⟨K.ten_iff.2 fun c hc => (hr c hc).trans (ht c hc),
    K.sum_iff.2 ⟨_, eb _, fun c _ => ev_zero fun i => by rw [eb' _ (by rw [lw, eu, len_array]), hw]⟩⟩
theorem total_spec (s e) (hs : (readPower ρ ty).sum s e) :
    Form.total P s ⦃ r s' => (readPower ρ ty).one r (∑ c ∈ range (coords ρ), e c) ∧ (readPower ρ ty).sum s' 0 ⦄ := by
  obtain ⟨t, et, ht⟩ := K.sum_iff.1 hs
  rw [Form.total, total_eq, K.coords]
  refine spec_bind (first_get et) fun _ e => e ▸ spec_bind (Polys.total_spec K.onR K.root t) fun r hr => spec_bind (first_mut et) ?_
  rintro ⟨_, back⟩ ⟨rfl, eb⟩
  refine spec_bind (full_mut _) ?_
  rintro ⟨u, back'⟩ ⟨eu, eb'⟩
  exact spec_bind (wipe_lanes K.onR u) fun w ⟨lw, hw⟩ => (spec_ok _).2 ⟨K.one_iff.2 (hr.trans (sum_congr rfl fun c hc => ht c (mem_range.1 hc))),
    K.sum_iff.2 ⟨_, eb _, fun c _ => ev_zero fun i => by rw [eb' _ (by rw [lw, eu, len_array]), hw]⟩⟩
theorem add_outer_spec (a b p f y v) (ha : (readPower ρ ty).ten a f) (hb : (readPower ρ ty).one b y) (hp : AreValues ρ p v) :
    Form.add_outer P a b p ⦃ r => (readPower ρ ty).ten r fun c => f c + y * v c ⦄ := by
  refine spec_bind (lend_array a) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  refine spec_bind (lanes_spec K.onR p) fun l hl => spec_bind (add_point_spec K.onR s b l (by rw [es, len_array]; rfl)) fun r ⟨lr, hr⟩ =>
    (spec_ok _).2 (K.ten_iff.2 fun c hc => ?_)
  rw [← K.ten_iff.1 ha c hc, ← K.one_iff.1 hb, mul_comm, ev, ev, ev, ← sm_mul, ← sm_add]
  exact sm_congr fun i hi => by rw [eb _ lr, hr c hc i hi, es, hl c hc, K.values_at hp hc]
end Kind

end Refine.LargeEngine.Power
