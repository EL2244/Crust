import Refine.Nunatak.Proof.Check.Basis
/-! # Level 0: the lanes -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
theorem lanes_val : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
theorem lane_lt {x s n : ℕ} (hx : x < 16) (hs : s < n) : x * n + s < 16 * n := by
  have : x * n + n ≤ 16 * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
  omega

/-! ## Tables -/

/-- The list holds the n scalars t 0 to t (n - 1). -/
def Tabled (R : Reading F B) (l : List B) (n : ℕ) (t : ℕ → R.K) : Prop := l.length = n ∧ SWf R l ∧ ∀ i < n, tab R l i = t i
theorem Tabled.concat {l : List B} {n t} {x : B} (h : Tabled R l n t) (a : R.swf x) (b : R.small x = t n) :
    Tabled R (l ++ [x]) (n + 1) t := ⟨by simp [h.1], h.2.1.concat a, fun i hi => by
  rw [tab_concat, h.1]; split
  · rename_i e; rw [b, e]
  · exact h.2.2 i (by omega)⟩
theorem Tabled.congr {l : List B} {n t t'} (h : Tabled R l n t) (e : ∀ i < n, t i = t' i) : Tabled R l n t' :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2 i hi).trans (e i hi)⟩
/-- One place changes. -/
theorem Tabled.set {l : List B} {n t t'} {x : B} {j : ℕ} (h : Tabled R l n t) (hj : j < n) (a : R.swf x) (b : R.small x = t' j)
    (e : ∀ i < n, i ≠ j → t i = t' i) : Tabled R (l.set j x) n t' := ⟨by simp [h.1], h.2.1.set a j, fun i hi => by
  rw [tab_set (h.1 ▸ hj)]; split
  · rename_i c; rw [b, c]
  · rename_i c; rw [h.2.2 i hi, e i hi c]⟩
theorem Held.set {l : List F} {n U U'} {x : F} {j : ℕ} (h : Held R l n U) (hj : j < n) (a : R.wf x) (b : R.val x = U' j)
    (e : ∀ i < n, i ≠ j → U i = U' i) : Held R (l.set j x) n U' := ⟨by simp [h.1], h.2.1.set a j, fun i hi => by
  rw [rd_set (h.1 ▸ hj)]; split
  · rename_i c; rw [b, c]
  · rename_i c; rw [h.2.2 i hi, e i hi c]⟩
theorem array_at {N : Usize} (s : Std.Array B N) (i : Usize) (h : i.val < s.val.length) (w : SWf R s.val) :
    Array.index_usize s i ⦃ x => R.swf x ∧ R.small x = tab R s.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, tab_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
theorem vec_at' (s : alloc.vec.Vec F) (i : Usize) (h : i.val < s.val.length) (w : Wf R s.val) :
    alloc.vec.Vec.index_usize s i ⦃ x => R.wf x ∧ R.val x = rd R s.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, rd_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
theorem widened_at (t : ℕ → R.K) {n s x k : ℕ} (hk : k < s) :
    widened t n s (x * s + k) = if k < n then t (x * n + k) else 0 := by
  have a : (x * s + k) % s = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have b : (x * s + k) / s = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  rw [widened, a, b]
theorem widen_copy (t : Slice B) (n x : Usize) (s : ℕ) (o : alloc.vec.Vec B) (h : t.val.length = 16 * n.val) (hx : x.val < 16)
    (le : n.val ≤ s) (cap : s ≤ 2 ^ 25) (w : SWf R t.val) (ho : Tabled R o.val (x.val * s) (widened (tab R t.val) n.val s)) :
    nunatak.proof.widen_loop0_loop0 ⟨0#usize, n⟩ t n o x ⦃ r =>
      Tabled R r.val (x.val * s + n.val) (widened (tab R t.val) n.val s) ⦄ := by
  have ta := @table_at F B R
  have big := usize_big
  unfold nunatak.proof.widen_loop0_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec B) => Tabled R o.val (x.val * s + k) (widened (tab R t.val) n.val s)) _ _ _ _
    (by simp) ho ?_ ?_
  · intro i it it' o hi e h'
    simp only [nunatak.proof.widen_loop0_loop0.body, e, bind_tc_ok]
    have := lane_lt hx hi
    have := lane_lt hx (hi.trans_le le)
    have := h'.1
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with ta as ⟨y, hy, ey⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ho' ▸ h'.concat hy ?_⟩
    rw [ey, widened_at _ (hi.trans_le le), if_pos hi, hb, ha]
  · intro it it' o e h'
    simp only [nunatak.proof.widen_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h'⟩
theorem widen_fill (sc : nunatak.field.Scalar B) (zero : sc.zero ⦃ x => R.swf x ∧ R.small x = 0 ⦄) (t : ℕ → R.K) (n s : Usize)
    (x : ℕ) (o : alloc.vec.Vec B) (hx : x < 16) (le : n.val ≤ s.val) (cap : s.val ≤ 2 ^ 25)
    (ho : Tabled R o.val (x * s.val + n.val) (widened t n.val s.val)) :
    nunatak.proof.widen_loop0_loop1 sc ⟨n, s⟩ o ⦃ r => Tabled R r.val (x * s.val + s.val) (widened t n.val s.val) ⦄ := by
  have big := usize_big
  unfold nunatak.proof.widen_loop0_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec B) => n.val ≤ k ∧ Tabled R o.val (x * s.val + k) (widened t n.val s.val)) _ _ _ _
    le ⟨le_rfl, ho⟩ ?_ ?_
  · intro i it it' o hi e ⟨hn, h'⟩
    simp only [nunatak.proof.widen_loop0_loop1.body, e, bind_tc_ok]
    have := lane_lt hx hi
    have := h'.1
    step with zero as ⟨y, hy, ey⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, ho' ▸ h'.concat hy ?_⟩
    rw [ey, widened_at _ hi, if_neg (by omega)]
  · intro it it' o e h'
    simp only [nunatak.proof.widen_loop0_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h'.2⟩
theorem widen_spec (sc : nunatak.field.Scalar B) (zero : sc.zero ⦃ x => R.swf x ∧ R.small x = 0 ⦄) (t : Slice B) (n s : Usize)
    (h : t.val.length = 16 * n.val) (le : n.val ≤ s.val) (cap : s.val ≤ 2 ^ 25) (w : SWf R t.val) :
    nunatak.proof.widen sc t n s ⦃ r => r.val.length = 16 * s.val ∧ SWf R r.val ∧
      ∀ i < 16 * s.val, tab R r.val i = widened (tab R t.val) n.val s.val i ⦄ := by
  have big := usize_big
  have l := lanes_val
  have copy := @widen_copy F B R
  have fill := widen_fill sc zero (tab R t.val)
  unfold nunatak.proof.widen nunatak.proof.widen_loop0
  step as ⟨a, ha⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec B) => Tabled R o.val (k * s.val) (widened (tab R t.val) n.val s.val)) _ _ _ _
    (by simp) ⟨by simp, by simp, fun _ h => by simp at h⟩ ?_ ?_
  · intro i it it' o hi e h'
    rw [l] at hi
    simp only [nunatak.proof.widen_loop0.body, e, bind_tc_ok]
    step with copy (s := s.val) as ⟨o₁, h₁⟩
    step with fill (x := i.val) as ⟨o₂, h₂⟩
    exact ⟨_, rfl, by rw [Nat.succ_mul]; exact h₂⟩
  · intro it it' o e h'
    simp only [nunatak.proof.widen_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, l ▸ h'⟩

variable (L : Laws fi R)
include L

/-! ## Sums over lanes and relations -/

theorem lane_sum (l : Slice B) (ω : Slice F) (r x : Usize) (s : F) (hr : r.val = ω.val.length)
    (h : l.val.length = 16 * ω.val.length) (hx : x.val < 16) (wl : SWf R l.val) (w : Wf R ω.val) (ws : R.wf s) (zs : R.val s = 0) :
    nunatak.proof.lane_sums_loop0_loop0 fi ⟨0#usize, r⟩ l ω r x s ⦃ y => R.wf y ∧
      R.val y = ∑ j ∈ range ω.val.length, rd R ω.val j * R.φ (tab R l.val (x.val * ω.val.length + j)) ⦄ := by
  have ta := @table_at F B R
  have sa := @slice_at F B R
  have scale := L.scale
  have add := L.add
  have := l.property
  unfold nunatak.proof.lane_sums_loop0_loop0
  refine index_loop _ (fun k (y : F) => R.wf y ∧
    R.val y = ∑ j ∈ range k, rd R ω.val j * R.φ (tab R l.val (x.val * ω.val.length + j))) _ _ _ _ (by simp) ⟨ws, by simpa⟩ ?_ ?_
  · intro i it it' y hi e ⟨wy, ey⟩
    simp only [nunatak.proof.lane_sums_loop0_loop0.body, e, bind_tc_ok]
    have := lane_lt hx hi
    step with sa as ⟨t, wt, et⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with ta as ⟨t₁, wt₁, et₁⟩
    step with scale as ⟨t₂, wt₂, et₂⟩
    step with add as ⟨z, wz, ez⟩
    exact ⟨_, rfl, wz, by rw [ez, ey, et₂, et, et₁, hb, ha, hr, sum_range_succ]⟩
  · intro it it' y e h'
    simp only [nunatak.proof.lane_sums_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hr ▸ h'⟩
theorem lane_sums_spec (l : Slice B) (ω : Slice F) (h : l.val.length = 16 * ω.val.length) (wl : SWf R l.val) (w : Wf R ω.val) :
    nunatak.proof.lane_sums fi l ω ⦃ r => Held R r.val 16 fun x =>
      -∑ j ∈ range ω.val.length, rd R ω.val j * R.φ (tab R l.val (x * ω.val.length + j)) ⦄ := by
  have big := usize_big
  have ln := lanes_val
  have zero := L.zero
  have neg := L.neg
  have inner := lane_sum L l ω (Slice.len ω)
  unfold nunatak.proof.lane_sums nunatak.proof.lane_sums_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun x =>
    -∑ j ∈ range ω.val.length, rd R ω.val j * R.φ (tab R l.val (x * ω.val.length + j))) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' o hi e h'
    rw [ln] at hi
    simp only [nunatak.proof.lane_sums_loop0.body, e, bind_tc_ok]
    have := h'.1
    step with zero as ⟨s, ws, es⟩
    step with inner as ⟨y, wy, ey⟩
    step with neg as ⟨t, wt, et⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, ho' ▸ h'.concat wt (by rw [et, ey])⟩
  · intro it it' o e h'
    simp only [nunatak.proof.lane_sums_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ln ▸ h'⟩
theorem at_lane (t : Slice B) (a : Slice F) (n slot : Usize) (s : F) (h : t.val.length = 16 * n.val) (ha : a.val.length = 16)
    (hs : slot.val < n.val) (wt : SWf R t.val) (w : Wf R a.val) (ws : R.wf s) (zs : R.val s = 0) :
    nunatak.proof.at_lanes_loop0_loop0 fi ⟨0#usize, nunatak.params.LANES⟩ t a n slot s ⦃ y => R.wf y ∧
      R.val y = ∑ x ∈ range 16, rd R a.val x * R.φ (tab R t.val (x * n.val + slot.val)) ⦄ := by
  have ta := @table_at F B R
  have sa := @slice_at F B R
  have scale := L.scale
  have add := L.add
  have ln := lanes_val
  have := t.property
  unfold nunatak.proof.at_lanes_loop0_loop0
  refine index_loop _ (fun k (y : F) => R.wf y ∧
    R.val y = ∑ x ∈ range k, rd R a.val x * R.φ (tab R t.val (x * n.val + slot.val))) _ _ _ _ (by simp) ⟨ws, by simpa⟩ ?_ ?_
  · intro i it it' y hi e ⟨wy, ey⟩
    rw [ln] at hi
    simp only [nunatak.proof.at_lanes_loop0_loop0.body, e, bind_tc_ok]
    have := lane_lt hi hs
    step with sa as ⟨u, wu, eu⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with ta as ⟨t₁, wt₁, et₁⟩
    step with scale as ⟨t₂, wt₂, et₂⟩
    step with add as ⟨z, wz, ez⟩
    exact ⟨_, rfl, wz, by rw [ez, ey, et₂, eu, et₁, hc, hb, sum_range_succ]⟩
  · intro it it' y e h'
    simp only [nunatak.proof.at_lanes_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ln ▸ h'⟩
theorem at_lanes_spec (t : Slice B) (a : Slice F) (n : ℕ) (h : t.val.length = 16 * n) (ha : a.val.length = 16)
    (wt : SWf R t.val) (w : Wf R a.val) : nunatak.proof.at_lanes fi t a ⦃ r => Held R r.val n fun s =>
      ∑ x ∈ range 16, rd R a.val x * R.φ (tab R t.val (x * n + s)) ⦄ := by
  have ln := lanes_val
  have zero := L.zero
  have inner := at_lane L t a
  unfold nunatak.proof.at_lanes nunatak.proof.at_lanes_loop0
  step as ⟨m, hm⟩
  obtain rfl : n = m.val := by rw [hm, ln, Slice.len_val, Slice.length, h]; omega
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun s =>
    ∑ x ∈ range 16, rd R a.val x * R.φ (tab R t.val (x * m.val + s))) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' o hi e h'
    simp only [nunatak.proof.at_lanes_loop0.body, e, bind_tc_ok]
    have := h'.1
    step with zero as ⟨s, ws, es⟩
    step with inner as ⟨y, wy, ey⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, ho' ▸ h'.concat wy ey⟩
  · intro it it' o e h'
    simp only [nunatak.proof.at_lanes_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h'⟩
theorem psi_row (c a : Slice F) (x : Usize) (s : F) (h : c.val.length = 256) (ha : a.val.length = 16) (hx : x.val < 16)
    (wc : Wf R c.val) (w : Wf R a.val) (ws : R.wf s) (zs : R.val s = 0) :
    nunatak.proof.psi_at_loop0_loop0 fi ⟨0#usize, nunatak.params.LANES⟩ c a x s ⦃ y => R.wf y ∧
      R.val y = ∑ y ∈ range 16, rd R a.val y * rd R c.val (x.val * 16 + y) ⦄ := by
  have sa := @slice_at F B R
  have mul := L.mul
  have add := L.add
  have ln := lanes_val
  have big := usize_big
  unfold nunatak.proof.psi_at_loop0_loop0
  refine index_loop _ (fun k (y : F) => R.wf y ∧ R.val y = ∑ y ∈ range k, rd R a.val y * rd R c.val (x.val * 16 + y)) _ _ _ _
    (by simp) ⟨ws, by simpa⟩ ?_ ?_
  · intro i it it' y hi e ⟨wy, ey⟩
    rw [ln] at hi
    simp only [nunatak.proof.psi_at_loop0_loop0.body, e, bind_tc_ok]
    step with sa as ⟨u, wu, eu⟩
    step as ⟨b, hb⟩
    rw [ln] at hb
    step as ⟨d, hd⟩
    step with sa as ⟨t₁, wt₁, et₁⟩
    step with mul as ⟨t₂, wt₂, et₂⟩
    step with add as ⟨z, wz, ez⟩
    exact ⟨_, rfl, wz, by rw [ez, ey, et₂, eu, et₁, hd, hb, sum_range_succ]⟩
  · intro it it' y e h'
    simp only [nunatak.proof.psi_at_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ln ▸ h'⟩
theorem psi_at_spec (c a : Slice F) (h : c.val.length = 256) (ha : a.val.length = 16) (wc : Wf R c.val) (w : Wf R a.val) :
    nunatak.proof.psi_at fi c a ⦃ y => R.wf y ∧
      R.val y = ∑ x ∈ range 16, rd R a.val x * ∑ y ∈ range 16, rd R a.val y * rd R c.val (x * 16 + y) ⦄ := by
  have sa := @slice_at F B R
  have zero := L.zero
  have mul := L.mul
  have add := L.add
  have ln := lanes_val
  have inner := psi_row L c a
  unfold nunatak.proof.psi_at nunatak.proof.psi_at_loop0
  step with zero as ⟨s, ws, es⟩
  refine index_loop _ (fun k (y : F) => R.wf y ∧
    R.val y = ∑ x ∈ range k, rd R a.val x * ∑ y ∈ range 16, rd R a.val y * rd R c.val (x * 16 + y)) _ _ _ _
    (by simp) ⟨ws, by simp [es]⟩ ?_ ?_
  · intro i it it' y hi e ⟨wy, ey⟩
    rw [ln] at hi
    simp only [nunatak.proof.psi_at_loop0.body, e, bind_tc_ok]
    step with zero as ⟨r, wr, er⟩
    step with inner as ⟨r₁, wr₁, er₁⟩
    step with sa as ⟨u, wu, eu⟩
    step with mul as ⟨t₂, wt₂, et₂⟩
    step with add as ⟨z, wz, ez⟩
    exact ⟨_, rfl, wz, by rw [ez, ey, et₂, eu, er₁, sum_range_succ _ i.val]⟩
  · intro it it' y e h'
    simp only [nunatak.proof.psi_at_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ln ▸ h'⟩
theorem psi_values_spec (c : Slice F) (h : c.val.length = 256) (w : Wf R c.val) :
    nunatak.proof.psi_values fi c ⦃ r => Held R r.val 15 fun p => ∑ x ∈ range 16, lag R.nd 1 16 (x + 1) (R.nd (17 + p)) *
      ∑ y ∈ range 16, lag R.nd 1 16 (y + 1) (R.nd (17 + p)) * rd R c.val (x * 16 + y) ⦄ := by
  have ln := lanes_val
  have big := usize_big
  have node := L.node
  have basis := basis_spec L
  have psi := psi_at_spec L c
  unfold nunatak.proof.psi_values nunatak.proof.PSI_NODES nunatak.proof.psi_values_loop
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  step as ⟨g, hg⟩
  step as ⟨n, hn⟩
  have eb : b.val = 17 := by omega
  have en : n.val = 32 := by omega
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => 17 ≤ k ∧ Held R o.val (k - 17) fun p =>
    ∑ x ∈ range 16, lag R.nd 1 16 (x + 1) (R.nd (17 + p)) *
      ∑ y ∈ range 16, lag R.nd 1 16 (y + 1) (R.nd (17 + p)) * rd R c.val (x * 16 + y)) _ _ _ _ (by omega)
    ⟨by omega, by rw [eb]; exact .nil _⟩ ?_ ?_
  · intro i it it' o hi e ⟨lo, h'⟩
    simp only [nunatak.proof.psi_values_loop.body, e, bind_tc_ok]
    have := h'.1
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have ep : p.val = 16 := by rw [hp, UScalar.cast_val_eq, ln]; rfl
    have eq : q.val = i.val := by rw [hq, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step with node as ⟨t, wt, et⟩
    step with basis as ⟨v, hv⟩
    have lv : (alloc.vec.Vec.deref v).val.length = 16 := by rw [deref_val, hv.1, ep]
    have wv : Wf R (alloc.vec.Vec.deref v).val := by rw [deref_val]; exact hv.2.1
    step with psi as ⟨y, wy, ey⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho', show i.val + 1 - 17 = i.val - 17 + 1 by omega]
    refine h'.concat wy ?_
    have at' (x : ℕ) (hx : x ∈ range 16) : rd R v.val x = lag R.nd 1 16 (x + 1) (R.nd (17 + (i.val - 17))) := by
      rw [hv.2.2 x (by rw [ep]; simpa using hx), ep, et, eq, show 17 + (i.val - 17) = i.val by omega, Nat.add_comm x 1]
    rw [ey, deref_val]
    exact sum_congr rfl fun x hx => by rw [at' x hx, sum_congr rfl fun y hy => by rw [at' y hy]]
  · intro it it' o e h'
    simp only [nunatak.proof.psi_values_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by have := h'.2; rwa [en] at this⟩

/-! ## The weights of the slots -/

omit L in
theorem rel_slot : ∀ (pr : List ℕ) (j t : ℕ) (h : j < pr.length), t < pr[j] → rel pr ((pr.take j).sum + t) = j
  | a :: pr, 0, t, _, h => by simpa using Nunatak.Engine.Check.rel_cons_lt a pr h
  | a :: pr, j + 1, t, l, h => by
    rw [List.take_succ_cons, List.sum_cons, Nat.add_assoc, Nunatak.Engine.Check.rel_cons_add,
      rel_slot pr j t (by simpa using l) (by simpa using h)]
omit L in
theorem take_succ (p : List U32) (j : ℕ) (h : j < p.length) :
    ((nats p).take (j + 1)).sum = ((nats p).take j).sum + p[j].val ∧ ((nats p).take (j + 1)).sum ≤ (nats p).sum := by
  refine ⟨?_, ?_⟩
  · rw [List.sum_take_succ _ _ (by simpa [nats] using h)]; simp [nats]
  · conv_rhs => rw [← List.take_append_drop (j + 1) (nats p), List.sum_append]
    omega
theorem weigh_relation (v₀ : List F) (pr : List ℕ) (ω : Slice F) (v : Slice F) (n : U32) (slot j : Usize)
    (le : slot.val + n.val ≤ v₀.length) (hj : j.val < ω.val.length) (w : Wf R ω.val)
    (hrel : ∀ t < n.val, rel pr (slot.val + t) = j.val) (h : Held R v.val v₀.length fun s =>
      if s < slot.val then rd R v₀ s * rd R ω.val (rel pr s) else rd R v₀ s) :
    nunatak.proof.weigh_loop0_loop0 fi ⟨0#u32, n⟩ v ω slot j ⦃ r k => k.val = slot.val + n.val ∧ Held R r.val v₀.length fun s =>
      if s < slot.val + n.val then rd R v₀ s * rd R ω.val (rel pr s) else rd R v₀ s ⦄ := by
  have sa := @slice_at F B R
  have mul := L.mul
  unfold nunatak.proof.weigh_loop0_loop0
  refine span_loop steps32 _ (fun k (x : Slice F × Usize) => x.2.val = slot.val + k ∧ Held R x.1.val v₀.length fun s =>
    if s < slot.val + k then rd R v₀ s * rd R ω.val (rel pr s) else rd R v₀ s) _ _ _ (v, slot) ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨x, k⟩ - hi e ⟨hk, h'⟩
    dsimp only at hk h'
    simp only [nunatak.proof.weigh_loop0_loop0.body, e, bind_tc_ok]
    have := h'.1
    have := h'.2.1
    have := x.property
    step with sa as ⟨t, wt, et⟩
    step with sa as ⟨t₁, wt₁, et₁⟩
    step with mul as ⟨t₂, wt₂, et₂⟩
    step as ⟨y, hy⟩
    step as ⟨k', hk'⟩
    refine .inl ⟨_, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [hy, Slice.set_val_eq]
    refine h'.set (by omega) wt₂ ?_ fun s _ d => ?_
    · rw [et₂, et, et₁, h'.2.2 _ (by omega)]
      beta_reduce
      rw [if_neg (show ¬ k.val < slot.val + i.val by omega), if_pos (show k.val < slot.val + (i.val + 1) by omega), hk, hrel _ hi]
    · by_cases c : s < slot.val + i.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
  · rintro it it' ⟨x, k⟩ e h'
    simp only [nunatak.proof.weigh_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h'⟩
theorem weigh_spec (v : Slice F) (p : Slice U32) (ω : Slice F) (le : (nats p.val).sum ≤ v.val.length)
    (hω : ω.val.length = p.val.length) (wv : Wf R v.val) (w : Wf R ω.val) :
    nunatak.proof.weigh fi v p ω ⦃ r => Held R r.val v.val.length fun s =>
      if s < (nats p.val).sum then rd R v.val s * rd R ω.val (rel (nats p.val) s) else rd R v.val s ⦄ := by
  have inner := weigh_relation L v.val (nats p.val) ω
  unfold nunatak.proof.weigh nunatak.proof.weigh_loop0
  refine index_loop _ (fun k (x : Slice F × Usize) => x.2.val = ((nats p.val).take k).sum ∧ Held R x.1.val v.val.length fun s =>
    if s < x.2.val then rd R v.val s * rd R ω.val (rel (nats p.val) s) else rd R v.val s) _ _ _ (v, 0#usize) (by simp)
    ⟨by simp, (Held.self wv).congr fun _ _ => by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, k⟩ hj e ⟨hk, h'⟩
    dsimp only at hk h'
    have hj' : j.val < p.val.length := by simpa using hj
    simp only [nunatak.proof.weigh_loop0.body, e, bind_tc_ok]
    obtain ⟨t₁, t₂⟩ := take_succ p.val j.val hj'
    step as ⟨n, hn⟩
    have hrel : ∀ t < n.val, rel (nats p.val) (k.val + t) = j.val := fun t ht => by
      rw [hk]; exact rel_slot _ _ _ (by simpa [nats] using hj') (by simpa [nats, hn] using ht)
    have : k.val + n.val ≤ v.val.length := by rw [hn]; omega
    step with inner as ⟨y, k', a, b⟩
    exact ⟨_, rfl, by dsimp only; rw [a, t₁, hk, hn], by dsimp only; rw [a]; exact b⟩
  · rintro it it' ⟨x, k⟩ e ⟨hk, h'⟩
    simp only [nunatak.proof.weigh_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    dsimp only at hk h'
    rwa [hk, List.take_of_length_le (by simp [nats])] at h'

/-! ## Products across lanes -/

omit L in
theorem gather (u v : Slice B) (s slot : Usize) (us vs : Std.Array B 16#usize) (hu : u.val.length = 16 * s.val)
    (hv : v.val.length = 16 * s.val) (hs : slot.val < s.val) (wu : SWf R u.val) (wv : SWf R v.val) (a : SWf R us.val)
    (b : SWf R vs.val) : nunatak.proof.add_outer_loop0 ⟨0#usize, nunatak.params.LANES⟩ u v s slot us vs ⦃ x y =>
      Tabled R x.val 16 (fun k => tab R u.val (k * s.val + slot.val)) ∧
      Tabled R y.val 16 fun k => tab R v.val (k * s.val + slot.val) ⦄ := by
  have ta := @table_at F B R
  have ln := lanes_val
  have := u.property
  unfold nunatak.proof.add_outer_loop0
  refine index_loop _ (fun j (x : Std.Array B 16#usize × Std.Array B 16#usize) =>
    Tabled R x.1.val 16 (fun k => if k < j then tab R u.val (k * s.val + slot.val) else tab R us.val k) ∧
    Tabled R x.2.val 16 fun k => if k < j then tab R v.val (k * s.val + slot.val) else tab R vs.val k) _ _ _ (us, vs) (by simp)
    ⟨⟨us.property, a, fun _ _ => by simp⟩, ⟨vs.property, b, fun _ _ => by simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, hy⟩
    rw [ln] at hi
    simp only [nunatak.proof.add_outer_loop0.body, e, bind_tc_ok]
    have := lane_lt hi hs
    step as ⟨a₁, h₁⟩
    step as ⟨a₂, h₂⟩
    step with ta as ⟨t, wt, et⟩
    step as ⟨x', hx'⟩
    step as ⟨a₃, h₃⟩
    step as ⟨a₄, h₄⟩
    step with ta as ⟨t', wt', et'⟩
    step as ⟨y', hy'⟩
    have other {P Q : ℕ → R.K} (k : ℕ) (_ : k < 16) (d : k ≠ i.val) :
        (if k < i.val then P k else Q k) = if k < i.val + 1 then P k else Q k := by
      by_cases c : k < i.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
    refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
    · rw [hx', Array.set_val_eq]
      exact hx.set hi wt (by rw [et, h₂, h₁, if_pos (by omega)]) other
    · rw [hy', Array.set_val_eq]
      exact hy.set hi wt' (by rw [et', h₄, h₃, if_pos (by omega)]) other
  · rintro it it' ⟨x, y⟩ e ⟨hx, hy⟩
    simp only [nunatak.proof.add_outer_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx.congr fun k hk => if_pos (ln ▸ hk), hy.congr fun k hk => if_pos (ln ▸ hk)⟩
theorem outer_row (M P Q : ℕ → R.K) (m : Slice B) (us vs : Std.Array B 16#usize) (x : Usize) (hx : x.val < 16)
    (hu : Tabled R us.val 16 P) (hv : Tabled R vs.val 16 Q)
    (h : Tabled R m.val 256 fun k => if k < x.val * 16 then M k + P (k / 16) * Q (k % 16) else M k) :
    nunatak.proof.add_outer_loop1_loop0 fi.ScalarInst ⟨0#usize, nunatak.params.LANES⟩ m us vs x ⦃ r =>
      Tabled R r.val 256 fun k => if k < x.val * 16 + 16 then M k + P (k / 16) * Q (k % 16) else M k ⦄ := by
  have ta := @table_at F B R
  have aa := @array_at F B R 16#usize
  have mul := L.smul
  have add := L.sadd
  have ln := lanes_val
  have big := usize_big
  have := hu.1; have := hu.2.1; have := hv.1; have := hv.2.1
  unfold nunatak.proof.add_outer_loop1_loop0
  refine index_loop _ (fun j (r : Slice B) => Tabled R r.val 256 fun k =>
    if k < x.val * 16 + j then M k + P (k / 16) * Q (k % 16) else M k) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' r hi e h'
    rw [ln] at hi
    simp only [nunatak.proof.add_outer_loop1_loop0.body, e, bind_tc_ok]
    have := h'.1; have := h'.2.1
    step as ⟨a₁, h₁⟩
    rw [ln] at h₁
    step as ⟨a₂, h₂⟩
    step with ta as ⟨t, wt, et⟩
    step with aa as ⟨t₁, wt₁, et₁⟩
    step with aa as ⟨t₂, wt₂, et₂⟩
    step with mul as ⟨t₃, wt₃, et₃⟩
    step with add as ⟨t₄, wt₄, et₄⟩
    step as ⟨a₃, h₃⟩
    rw [ln] at h₃
    step as ⟨a₄, h₄⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', Slice.set_val_eq]
    refine h'.set (by omega) wt₄ ?_ fun k _ d => ?_
    · rw [et₄, et, et₃, et₁, et₂, h'.2.2 _ (by omega), show a₄.val = a₂.val by omega]
      beta_reduce
      rw [if_neg (show ¬ a₂.val < x.val * 16 + i.val by omega), if_pos (show a₂.val < x.val * 16 + (i.val + 1) by omega),
        hu.2.2 _ hx, hv.2.2 _ hi, show a₂.val / 16 = x.val by omega, show a₂.val % 16 = i.val by omega]
    · by_cases c : k < x.val * 16 + i.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
  · intro it it' r e h'
    simp only [nunatak.proof.add_outer_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, ln ▸ h'⟩
theorem outer_rows (M P Q : ℕ → R.K) (m : Slice B) (us vs : Std.Array B 16#usize) (hu : Tabled R us.val 16 P)
    (hv : Tabled R vs.val 16 Q) (h : Tabled R m.val 256 M) :
    nunatak.proof.add_outer_loop1 fi.ScalarInst ⟨0#usize, nunatak.params.LANES⟩ m us vs ⦃ r =>
      Tabled R r.val 256 fun k => M k + P (k / 16) * Q (k % 16) ⦄ := by
  have ln := lanes_val
  unfold nunatak.proof.add_outer_loop1
  refine index_loop _ (fun j (r : Slice B) => Tabled R r.val 256 fun k =>
    if k < j * 16 then M k + P (k / 16) * Q (k % 16) else M k) _ _ _ _ (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' r hi e h'
    rw [ln] at hi
    simp only [nunatak.proof.add_outer_loop1.body, e, bind_tc_ok]
    have row := outer_row L M P Q r us vs i hi hu hv h'
    step with row as ⟨r', hr'⟩
    exact ⟨_, rfl, by rw [Nat.succ_mul]; exact hr'⟩
  · intro it it' r e h'
    simp only [nunatak.proof.add_outer_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h'.congr fun k hk => if_pos (by rw [ln]; omega)⟩
theorem add_outer_spec (M : ℕ → R.K) (m u v : Slice B) (s slot : Usize) (hu : u.val.length = 16 * s.val)
    (hv : v.val.length = 16 * s.val) (hs : slot.val < s.val) (wu : SWf R u.val) (wv : SWf R v.val) (h : Tabled R m.val 256 M) :
    nunatak.proof.add_outer fi.ScalarInst m u v s slot ⦃ r => Tabled R r.val 256 fun k =>
      M k + tab R u.val (k / 16 * s.val + slot.val) * tab R v.val (k % 16 * s.val + slot.val) ⦄ := by
  have zero := L.szero
  have := L.sclears
  have rep (t : B) (wt : R.swf t) : SWf R (Array.repeat 16#usize t).val := fun x hx => by
    rw [Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; exact wt
  unfold nunatak.proof.add_outer
  step with zero as ⟨t, wt, et⟩
  step with zero as ⟨t', wt', et'⟩
  have take := gather u v s slot _ _ hu hv hs wu wv (rep t wt) (rep t' wt')
  step with take as ⟨us, vs, a, b⟩
  have rows := outer_rows L M _ _ m us vs a b h
  step with rows as ⟨r, hr⟩
  step
  step
  exact hr
theorem relation_outer_spec (m u v : Slice B) (s slot n : Usize) (hm : m.val.length = 256) (hu : u.val.length = 16 * s.val)
    (hv : v.val.length = 16 * s.val) (hs : slot.val + n.val ≤ s.val) (wm : SWf R m.val) (wu : SWf R u.val) (wv : SWf R v.val) :
    nunatak.proof.relation_outer fi.ScalarInst m u v s slot n ⦃ r => Tabled R r.val 256 fun k => ∑ t ∈ range n.val,
      tab R u.val (k / 16 * s.val + (slot.val + t)) * tab R v.val (k % 16 * s.val + (slot.val + t)) ⦄ := by
  have zero := L.szero
  have ln := lanes_val
  have big := usize_big
  have clear (e : Usize) (he : e.val = 256) : nunatak.proof.relation_outer_loop0 fi.ScalarInst ⟨0#usize, e⟩ m ⦃ r =>
      Tabled R r.val 256 fun _ => 0 ⦄ := by
    unfold nunatak.proof.relation_outer_loop0
    refine index_loop _ (fun j (r : Slice B) => Tabled R r.val 256 fun k => if k < j then 0 else tab R m.val k) _ _ _ _
      (by simp) ⟨hm, wm, fun _ _ => by simp⟩ ?_ ?_
    · intro i it it' r hi ex h'
      simp only [nunatak.proof.relation_outer_loop0.body, ex, bind_tc_ok]
      have := h'.1
      step with zero as ⟨t, wt, et⟩
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', Slice.set_val_eq]
      refine h'.set (by omega) wt (by rw [et, if_pos (by omega)]) fun k _ d => ?_
      by_cases c : k < i.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
    · intro it it' r ex h'
      simp only [nunatak.proof.relation_outer_loop0.body, ex, bind_tc_ok]
      exact ⟨_, rfl, h'.congr fun k hk => if_pos (by omega)⟩
  unfold nunatak.proof.relation_outer nunatak.proof.relation_outer_loop1
  step as ⟨e, he⟩
  rw [ln] at he
  step with clear as ⟨m₁, h₁⟩
  refine index_loop _ (fun j (r : Slice B) => Tabled R r.val 256 fun k => ∑ t ∈ range j,
    tab R u.val (k / 16 * s.val + (slot.val + t)) * tab R v.val (k % 16 * s.val + (slot.val + t))) _ _ _ _ (by simp)
    (h₁.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' r hi ex h'
    simp only [nunatak.proof.relation_outer_loop1.body, ex, bind_tc_ok]
    step as ⟨a, ha⟩
    have one := add_outer_spec L _ r u v s a hu hv (by omega) wu wv h'
    step with one as ⟨r', hr'⟩
    exact ⟨_, rfl, hr'.congr fun k _ => by rw [sum_range_succ, ha]⟩
  · intro it it' r ex h'
    simp only [nunatak.proof.relation_outer_loop1.body, ex, bind_tc_ok]
    exact ⟨_, rfl, h'⟩
theorem cross_relation (C : ℕ → R.E) (M : ℕ → R.K) (ω : Slice F) (c : alloc.vec.Vec F) (m : Std.Array B 256#usize) (e j : Usize)
    (he : e.val = 256) (hj : j.val < ω.val.length) (w : Wf R ω.val) (hc : Held R c.val 256 C) (hm : Tabled R m.val 256 M) :
    nunatak.proof.cross_loop0_loop0 fi ⟨0#usize, e⟩ ω c m j ⦃ r =>
      Held R r.val 256 fun k => C k + rd R ω.val j.val * R.φ (M k) ⦄ := by
  have sa := @slice_at F B R
  have va := @vec_at' F B R
  have aa := @array_at F B R 256#usize
  have scale := L.scale
  have add := L.add
  have := hm.1; have := hm.2.1
  unfold nunatak.proof.cross_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec F) => Held R r.val 256 fun k =>
    if k < i then C k + rd R ω.val j.val * R.φ (M k) else C k) _ _ _ _ (by simp) (hc.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' r hi ex h'
    simp only [nunatak.proof.cross_loop0_loop0.body, ex, bind_tc_ok, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    have := h'.1; have := h'.2.1
    step with va as ⟨t, wt, et⟩
    step with sa as ⟨t₁, wt₁, et₁⟩
    step with aa as ⟨t₂, wt₂, et₂⟩
    step with scale as ⟨t₃, wt₃, et₃⟩
    step with add as ⟨t₄, wt₄, et₄⟩
    step as ⟨y, back, hy, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine h'.set (by omega) wt₄ ?_ fun k _ d => ?_
    · rw [et₄, et, et₃, et₁, et₂, h'.2.2 _ (by omega), hm.2.2 _ (by omega)]
      beta_reduce
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    · by_cases c : k < i.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
  · intro it it' r ex h'
    simp only [nunatak.proof.cross_loop0_loop0.body, ex, bind_tc_ok]
    exact ⟨_, rfl, h'.congr fun k hk => if_pos (by omega)⟩
theorem cross_spec (p : Slice U32) (u v : Slice B) (ω : Slice F) (s : ℕ) (hu : u.val.length = 16 * s) (hv : v.val.length = 16 * s)
    (le : (nats p.val).sum ≤ s) (hω : ω.val.length = p.val.length) (wu : SWf R u.val) (wv : SWf R v.val) (w : Wf R ω.val) :
    nunatak.proof.cross fi p u v ω ⦃ r => Held R r.val 256 fun k => ∑ t ∈ range (nats p.val).sum,
      rd R ω.val (rel (nats p.val) t) * R.φ (tab R u.val (k / 16 * s + t) * tab R v.val (k % 16 * s + t)) ⦄ := by
  have zero := L.szero
  have zeros := zeros_spec L
  have := L.sclears
  have ln := lanes_val
  have big := usize_big
  unfold nunatak.proof.cross
  step as ⟨st, hs⟩
  obtain rfl : s = st.val := by rw [hs, ln, Slice.len_val, Slice.length, hu]; omega
  step as ⟨e, he⟩
  replace he : e.val = 256 := by rw [he, ln]
  step with zeros as ⟨c, hc⟩
  step with zero as ⟨t, wt, et⟩
  have rep : SWf R (Array.repeat 256#usize t).val := fun x hx => by
    rw [Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; exact wt
  have main : nunatak.proof.cross_loop0 fi ⟨0#usize, Slice.len p⟩ p u v ω st c (Array.repeat 256#usize t) 0#usize ⦃ r _ =>
      Held R r.val 256 fun k => ∑ t ∈ range (nats p.val).sum,
        rd R ω.val (rel (nats p.val) t) * R.φ (tab R u.val (k / 16 * st.val + t) * tab R v.val (k % 16 * st.val + t)) ⦄ := by
    unfold nunatak.proof.cross_loop0
    refine index_loop _ (fun j (x : alloc.vec.Vec F × Std.Array B 256#usize × Usize) => x.2.2.val = ((nats p.val).take j).sum ∧
      SWf R x.2.1.val ∧ Held R x.1.val 256 fun k => ∑ t ∈ range x.2.2.val,
        rd R ω.val (rel (nats p.val) t) * R.φ (tab R u.val (k / 16 * st.val + t) * tab R v.val (k % 16 * st.val + t))) _ _ _
      (c, Array.repeat 256#usize t, 0#usize) (by simp) ⟨by simp, rep, he ▸ hc.congr fun _ _ => by simp⟩ ?_ ?_
    · rintro j it it' ⟨x, m, k⟩ hj ex ⟨hk, wm, h'⟩
      dsimp only at hk wm h'
      have hj' : j.val < p.val.length := by simpa using hj
      obtain ⟨t₁, t₂⟩ := take_succ p.val j.val hj'
      simp only [nunatak.proof.cross_loop0.body, ex, bind_tc_ok]
      step as ⟨sl, back, hsl, hb⟩
      step as ⟨n, hn⟩
      step as ⟨n', hn'⟩
      have en : n'.val = p.val[j.val].val := by rw [hn', ← hn]; exact U32.cast_Usize_val_eq n
      have one := relation_outer_spec L sl u v st k n' (by rw [hsl]; exact m.property) hu hv (by omega) (hsl ▸ wm) wu wv
      step with one as ⟨m₁, h₁⟩
      step as ⟨n₂, hn₂⟩
      step as ⟨n₃, hn₃⟩
      have en₃ : n₃.val = n'.val := by rw [en, hn₃, ← hn₂]; exact U32.cast_Usize_val_eq n₂
      step as ⟨k', hk'⟩
      step as ⟨e', he'⟩
      rw [ln] at he'
      have eb : (back m₁).val = m₁.val := by rw [hb]; exact Array.from_slice_val _ _ h₁.1
      have two := cross_relation L _ _ ω x (back m₁) e' j he' (hω ▸ hj') w h' (eb ▸ h₁)
      step with two as ⟨c', hc'⟩
      refine ⟨_, rfl, by dsimp only; omega, eb ▸ h₁.2.1, hc'.congr fun y _ => ?_⟩
      dsimp only
      rw [hk', en₃, sum_range_add, map_sum, mul_sum]
      refine congrArg _ (sum_congr rfl fun z hz => ?_)
      rw [hk, rel_slot _ _ _ (by simpa [nats] using hj') (by simpa [nats, en] using mem_range.1 hz)]
    · rintro it it' ⟨x, m, k⟩ ex ⟨hk, -, h'⟩
      simp only [nunatak.proof.cross_loop0.body, ex, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      dsimp only at hk h' ⊢
      rwa [hk, List.take_of_length_le (by simp [nats])] at h'
  step with main as ⟨r, m, hr⟩
  step
  exact hr

end Refine.Nunatak.Check
