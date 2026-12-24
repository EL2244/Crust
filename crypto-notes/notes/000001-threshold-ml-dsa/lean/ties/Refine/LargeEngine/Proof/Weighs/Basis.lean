import Refine.LargeEngine.Proof.Weighs.Loops
import Refine.LargeEngine.Proof.Traced
/-! # What one slot may hold -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

theorem unit_row (c : Usize) (h : c.val < 8) : supply.unit c ⦃ r => ∀ ρ, IsRow ρ r.val fun k => if k = c.val then 1 else 0 ⦄ := by
  unfold supply.unit
  simp only [aput (n := 8#usize) _ c _ h]
  refine (spec_ok _).2 fun ρ => row_eight.2 fun k hk => ?_
  rw [Array.set_val_eq, bang_set _ (by simpa using h)]
  split
  · exact scalar_one ρ
  · rw [Array.repeat_val, Gauss.bang_replicate _ (by simpa using hk)]; exact scalar_zero ρ
theorem unit_elem {a : Element} {c : ℕ} (h : ∀ ρ, IsRow ρ a.val fun k => if k = c then 1 else 0) (hc : c < coords ρ) : IsElem ρ a (zed ρ ^ c) :=
  row_congr (h ρ) fun k _ => by rw [coord_power hc]; split <;> simp
theorem unit_spec (c : Usize) (h : c.val < coords ρ) : supply.unit c ⦃ r => IsElem ρ r (zed ρ ^ c.val) ⦄ :=
  spec_mono (unit_row c (h.trans_le (coords_le ρ))) fun _ e => unit_elem e h
theorem units_spec (w : Usize) (h : w.val = coords ρ) : supply.units w ⦃ r => AreElems ρ r.val ((List.range (coords ρ)).map (zed ρ ^ ·)) ⦄ := by
  have := coords_le ρ
  unfold supply.units supply.units_loop
  rw [← h]
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.units_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  exacts [spec_bind (unit_spec c (h ▸ hc)) fun a ha => pushed hx ha, (spec_ok _).2 rfl]
theorem first_unit : (do let a ← supply.unit 0#usize; alloc.vec.Vec.push (alloc.vec.Vec.new Element) a) ⦃ r => AreElems ρ r.val [1] ⦄ :=
  spec_bind (unit_spec 0#usize (coords_pos ρ)) fun a ha => spec_mono (alloc.vec.Vec.push_spec _ a (by have := @usize_big; simp; omega))
    fun r e => e ▸ .cons (by simpa using ha) .nil

variable [L : Laws B ρ] (ne : ρ ≠ .Huge)
include ne
theorem aim_spec {a : Element} {y : Pt ρ} (ha : IsElem ρ a y) : supply.aim B a ⦃ r => IsElem ρ r (aim ρ y) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  obtain ⟨n, en, hn⟩ := lanes_ok ρ
  have := coords_le ρ
  have := lanes_le ρ
  unfold supply.aim supply.aim_loop0
  simp only [L.ring, en, bind_tc_ok]
  rw [aim, ← hn, ← zero_add (Finset.sum ..)]
  refine add_loop (IsElem ρ) _ _ _ _ _ ?_ (fun b it it' x g hb nx hx => ?_) fun it it' x nx => ?_
  · exact row_congr (cells_zero ρ 8).2 fun c _ => by rw [coord_zero]; rfl
  · simp only [supply.aim_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, ew]
    refine spec_bind (points.lane_out_spec B ne b (by omega)) fun row hr => spec_bind (points.lane_in_spec B ne b (by omega)) fun im hi => ?_
    refine spec_bind (Pₘ := fun v => IsScalar ρ v (0 + ∑ c ∈ range w.val, laneOut ρ b.val c * coord ρ y c)) ?_ fun v hv => ?_
    · unfold supply.aim_loop0_loop0
      refine add_loop (IsScalar ρ) _ _ _ _ _ (scalar_zero ρ) (fun c it it' x g hc nx hx => ?_) fun it it' x nx => ?_
      · simp only [supply.aim_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget row c (show _ < 8 by omega),
          aget a c (show _ < 8 by omega)]
        exact spec_bind (L.mul ne _ _ _ _ (row_eight.1 hr _ (by omega)) (elem_at ha (by omega))) fun _ h =>
          spec_bind (L.add ne _ _ _ _ hx h) fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
      · simp only [supply.aim_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    rw [zero_add, hw, ← outAt] at hv
    refine spec_bind (Pₘ := fun o : Element => Cells ρ 8 o.val (coord ρ g + ∑ c ∈ range w.val,
      Pi.single c (outAt ρ b.val y * coord ρ (laneIn ρ b.val) c))) ?_ fun o ho => (spec_ok _).2 ⟨_, rfl, row_congr ho.2 fun c hc => ?_⟩
    · unfold supply.aim_loop0_loop1
      refine add_loop (fun o : Element => Cells ρ 8 o.val) _ _ _ _ _ ⟨x.property, hx⟩ (fun c it it' x g hc nx hx => ?_) fun it it' x nx => ?_
      · simp only [supply.aim_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget x c (show _ < 8 by omega),
          aget im c (show _ < 8 by omega), aput x c _ (show _ < 8 by omega)]
        exact spec_bind (L.mul ne _ _ _ _ hv (elem_at hi (by omega))) fun _ h =>
          spec_bind (L.add ne _ _ _ _ (hx.at (by omega)) h) fun _ h => (spec_ok _).2 ⟨_, rfl, Array.set_val_eq .. ▸ hx.add (by omega) h⟩
      · simp only [supply.aim_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · rw [coord_add, coord_scale, Pi.add_apply, Finset.sum_apply, hw]
      simp only [Pi.single_apply, sum_ite_eq, mem_range]
      split
      · push_cast; rfl
      · rw [coord_past (laneIn ρ b.val) (by omega)]; simp
  · simp only [supply.aim_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem images_spec : supply.images B ⦃ r => AreElems ρ r.val ((List.range (lanes ρ)).map (laneIn ρ)) ⦄ := by
  obtain ⟨n, en, hn⟩ := lanes_ok ρ
  have := lanes_le ρ
  unfold supply.images supply.images_loop
  simp only [L.ring, en, bind_tc_ok]
  rw [← hn]
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.images_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  exacts [spec_bind (points.lane_in_spec B ne c (by omega)) fun a ha => pushed hx ha, (spec_ok _).2 rfl]
theorem kernel_spec (nq : ρ ≠ .Q) (n : Usize) (hn : n.val = 4) : supply.basis_loop1 B ⟨0#usize, n⟩ (alloc.vec.Vec.new Element) ⦃ r =>
    AreElems ρ r.val ([1, 2, 4, 5].map fun c => zed ρ ^ c - aim ρ (zed ρ ^ c)) ⦄ := by
  unfold supply.basis_loop1
  refine spec_mono (map_loop (IsElem ρ) (fun i => let c := [1, 2, 4, 5].getD i 0; zed ρ ^ c - aim ρ (zed ρ ^ c)) _ _ _ [] .nil (by simp; omega)
    (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_) fun r h => by rw [hn] at h; exact h
  · have k : supply.KERNEL.val[c.val]!.val = [1, 2, 4, 5].getD c.val 0 ∧ supply.KERNEL.val[c.val]!.val < 8 := by
      unfold supply.KERNEL
      have : c.val < 4 := by omega
      interval_cases c.val <;> simp
    simp only [supply.basis_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget supply.KERNEL c (show _ < 4 by omega), ← k.1]
    have u := unit_spec (ρ := ρ) _ (coords_eq nq ▸ k.2)
    exact spec_bind u fun a ha => spec_bind u fun b hb => spec_bind (aim_spec ne hb) fun d hd =>
      spec_bind (points.sub_spec B ne _ _ _ _ ha hd) fun e he => pushed hx he
  · simp only [supply.basis_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem trace_spec (nq : ρ ≠ .Q) (w : Usize) (hw : w.val = coords ρ) : (do
      let t ← points.traces B
      supply.basis_loop0 B ⟨0#usize, w⟩ (alloc.vec.Vec.new Element) t) ⦃ r =>
    AreElems ρ r.val (((List.range (coords ρ)).filter (· ≠ 5)).map fun c => zed ρ ^ c - traceRatio ρ c * zed ρ ^ 5) ⦄ := by
  have e8 := coords_eq nq
  refine spec_bind (points.traces_spec B ne) fun t ⟨_, ht⟩ => ?_
  have ht (k : ℕ) (h : k < 15) : IsScalar ρ t.val[k]! (traceAt ρ k 1) := by
    have l : k < t.val.length := h.trans_eq t.property.symm
    rw [bang l]; exact ht k l fun e => absurd e nq
  unfold supply.basis_loop0
  refine spec_mono (flat_loop (IsElem ρ) (fun c => if c ≠ 5 then [zed ρ ^ c - traceRatio ρ c * zed ρ ^ 5] else []) _ _ _ [] .nil
    (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_) fun r h => by rw [hw, e8] at h; rw [e8]; exact h
  · simp only [supply.basis_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget t c (show _ < 15 by omega),
      aget t 5#usize (show _ < 15 by simp)]
    refine spec_bind (unit_row c (by omega)) fun a ha => spec_bind (L.inverse ne _ _ (ht 5 (by omega))) fun i ⟨y, hy, ey⟩ =>
      spec_bind (L.mul ne _ _ _ _ (ht c.val (by omega)) hy) fun m hm => spec_bind (L.neg ne _ _ hm) fun n hn => ?_
    step as ⟨_, back, _, eb⟩
    split
    · rename_i c5
      have c5 : c.val ≠ 5 := (bne_val _ _).1 c5
      have l := hx.length_eq
      have : ((List.range c.val).flatMap fun c => if c ≠ 5 then [zed ρ ^ c - traceRatio ρ c * zed ρ ^ 5] else []).length ≤ 8 := by
        have : c.val < 8 := by omega
        interval_cases c.val <;> simp [List.range_succ]
      refine spec_bind (alloc.vec.Vec.push_spec x _ (by have := @usize_big; rw [List.nil_append] at l; omega)) fun o eo =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos c5, eo]
      refine List.rel_append hx (.cons ?_ .nil)
      have row := Cells.add (p := 5) (v := n) (y := -(traceAt ρ c.val 1 * y)) (n := 8) ⟨a.property, ha ρ⟩ (by omega) (by rwa [if_neg c5.symm, zero_add])
      rw [eb]
      refine elem_of_row (a := a.set 5#usize n) (by rw [Array.set_val_eq]; exact row.2) ?_ fun k h1 h2 => by omega
      rw [show ((fun k => if k = c.val then 1 else 0) + Pi.single 5 (-(traceAt ρ c.val 1 * y)) : ℕ → ℤ) =
        fun k => (if k = c.val then 1 else 0) + if k = 5 then -(traceAt ρ c.val 1 * y) else 0 from funext fun k => by simp [Pi.single_apply],
        elem_add, elem_single _ (by omega), elem_single _ (by omega), traceRatio, ← ey (.inr ((traced_holds.1 ρ nq).1)), ← Int.cast_mul, of_int]
      push_cast; ring
    · rename_i c5
      have c5 : ¬ c.val ≠ 5 := mt (bne_val c 5#usize).2 c5
      exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg c5, List.append_nil]⟩
  · simp only [supply.basis_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
omit ne
/-- What the calls on unknowns need of a kind. -/
def Tame (t : Terms) (ρ : Ring) (κ : Kind) : Prop := (ρ = .Huge → ∃ s, (s = .Whole ∨ s = .Level) ∧ (κ = .Wire s ∨ κ = .Aimed s)) ∧
  (κ = .Wire .OneTrace → ρ ≠ .Q) ∧ ∀ k, κ = .Wire (.Low k) → k.val ≤ t.slots.val
theorem basis_spec {t : Terms} {κ : Kind} (h : Tame t ρ κ) : supply.basis B κ ⦃ r => AreElems ρ r.val (basis ρ κ) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  unfold supply.basis
  simp only [L.ring, ew, bind_tc_ok]
  rcases κ with s | s | b | _
  · cases s
    case OneTrace => exact trace_spec (fun e => by simpa using h.1 e) (h.2.1 rfl) w hw
    all_goals first | exact first_unit | exact units_spec w hw | exact images_spec (B := B) fun e => by simpa using h.1 e
  · cases s <;> first | exact first_unit | exact images_spec (B := B) fun e => by simpa using h.1 e
  · cases b
    · by_cases q : ρ = .Q
      · have : w = 1#usize := (eq_val _ _).2 (by rw [hw, q]; rfl)
        simp only [this, basis, if_pos q, if_true, Bool.false_eq_true, if_false, bind_tc_ok]
        unfold supply.basis_loop1
        refine map_loop (IsElem ρ) (fun _ => 0) _ _ _ [] .nil (by simp) (fun c it it' x hc => by simp at hc) fun it it' x nx => ?_
        simp only [supply.basis_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
      · have : w ≠ 1#usize := fun e => by rw [e, coords_eq q] at hw; simp at hw
        simp only [this, basis, if_neg q, Bool.false_eq_true, if_false, bind_tc_ok, lift]
        exact kernel_spec (fun e => by simpa using h.1 e) q _ (by simp)
    · exact (spec_ok _).2 .nil
  · exact (spec_ok _).2 .nil

end Refine.LargeEngine.Proof.Frames
