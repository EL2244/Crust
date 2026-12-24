import Refine.Frazil.Proof.View.Digests
import Refine.Frazil.Proof.View.Shift
import Refine.SeedEngine.Proof.Fq
import Refine.MoulinCore.Proof.Pick.Join
import Refine.MoulinCore.Proof.Fips.Out
/-! # rd, Pick and the weights of lanes -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
open View
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem phases_spec (v : Slice U32) (x : Vec 6 Common.Fq) (hv : Below Common.q v.val x) : view.phases v ⦃ r => IsDigits r.val (phase x) ⦄ := by
  obtain ⟨lv, ev⟩ := below_get.1 hv
  have := usize_big
  unfold view.phases view.phases_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U16) => o.val.length = k ∧ ∀ i : Fin (6 * 256), i.val < k → (o.val[i.val]!).val = (phase x i).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 6 * 256 := by simpa [lv] using hi
    simp only [view.phases_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    have ea : a.val = (x ⟨i.val, hi⟩).val := by rw [← ev, ha, getElem!_pos v.val _ (by omega)]
    refine spec_bind (Refine.Moulin.Fips.reduce_spec _) fun f hf => ?_
    have ef : f.val = (x ⟨i.val, hi⟩).val := by
      rw [hf, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), ea, ZMod.natCast_zmod_val]
    refine spec_bind (Refine.Moulin.Steer.phase_spec ef) fun y hy => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o y (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', h1], fun k hk => ?_⟩
    rw [ho', Refine.Moulin.Steer.push_get]
    split <;> rename_i c
    · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext (c.trans h1)
      exact hy
    · exact h2 k (by omega)
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.phases_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, below_get.2 ⟨by simpa [lv] using h1, fun i => h2 i (by simp [lv])⟩⟩
theorem add_phases_spec (w : Slice U16) (moved : alloc.vec.Vec U16) (W V : Digits) (hw : IsDigits w.val W) (hm : IsDigits moved.val V) :
    view.picked_loop0 ⟨0#usize, moved.len⟩ w moved ⦃ r => IsDigits r.val (W + V) ⦄ := by
  obtain ⟨lw, ew⟩ := below_get.1 hw
  obtain ⟨lm, em⟩ := below_get.1 hm
  unfold view.picked_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U16) => o.val.length = 6 * 256 ∧
    ∀ i : Fin (6 * 256), (o.val[i.val]!).val = if i.val < k then (W i + V i).val else (V i).val) _ _ _ _ (by simp) ⟨lm, by simpa using em⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 6 * 256 := by simpa [lm] using hi
    simp only [view.picked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (V ⟨i.val, hi⟩).val := by
      have := h2 ⟨i.val, hi⟩
      rw [if_neg (lt_irrefl _)] at this
      rw [← this, ha, getElem!_pos o.val _ (by omega)]
    have eb : b.val = (W ⟨i.val, hi⟩).val := by rw [← ew, hb, getElem!_pos w.val _ (by omega)]
    have : a.val < 2 ^ 14 := ea ▸ ZMod.val_lt _
    have : b.val < 2 ^ 14 := eb ▸ ZMod.val_lt _
    step as ⟨c, hc⟩
    step as ⟨old, back, _, hback⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, h1], fun k => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, Refine.Moulin.Steer.set_get _ _ _ _ (by omega)]
    split <;> rename_i d
    · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext d
      rw [if_pos (Nat.lt_succ_self _), UScalar.val_and, ZMod.val_add, hc, ← ea, ← eb, Nat.add_comm]
      exact Nat.and_two_pow_sub_one_eq_mod _ 14
    · rw [h2 k]; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.picked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, below_get.2 ⟨h1, fun i => by rw [h2 i, if_pos (by simp [lm])]; rfl⟩⟩
theorem add_offset_spec (shift : alloc.vec.Vec U32) (offset : alloc.vec.Vec I64) (y : Vec 5 ℤ) (k : Fin 8192)
    (hs : Below Common.q shift.val (Common.modq y)) (ho : IntsAre offset.val (Refine.Moulin.Steer.shiftInt k)) :
    view.picked_loop1 ⟨0#usize, shift.len⟩ shift offset ⦃ r => Below Common.q r.val (Common.modq (y + Refine.Moulin.Steer.shiftInt k)) ⦄ := by
  obtain ⟨ls, es⟩ := below_get.1 hs
  have lo := ho.length
  generalize hz : Refine.Moulin.Steer.shiftInt k = z at *
  have small : ∀ i, |z i| ≤ 1 := fun i => by rw [← hz, Refine.Moulin.Steer.shiftInt]; split_ifs <;> decide
  unfold view.picked_loop1
  refine index_loop _ (fun n (o : alloc.vec.Vec U32) => o.val.length = 5 * 256 ∧ ∀ i : Fin (5 * 256),
    (o.val[i.val]!).val = if i.val < n then (Common.modq (y + z) i).val else (Common.modq y i).val) _ _ _ _ (by simp) ⟨ls, by simpa using es⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 5 * 256 := by simpa [ls] using hi
    simp only [view.picked_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (Common.modq y ⟨i.val, hi⟩).val := by
      have := h2 ⟨i.val, hi⟩
      rw [if_neg (lt_irrefl _)] at this
      rw [← this, ha, getElem!_pos o.val _ (by omega)]
    have eb : b.val = z ⟨i.val, hi⟩ := by
      have := List.getElem_of_eq ho (i := i.val) (by simp; omega)
      simp only [ints, List.getElem_map, List.getElem_ofFn] at this
      rw [hb]; exact this
    have sb := abs_le.1 (small ⟨i.val, hi⟩)
    simp only [lift, bind_tc_ok]
    have ec : (IScalar.cast .I32 b).val = b.val := by
      rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    refine spec_bind (Refine.Mldsa.from_signed_spec _ (by rw [ec, eb]; show _ < 8380417; omega)) fun c hc => ?_
    have lc : c.val < 8380417 := by have : (c.val : ℤ) = _ % 8380417 := hc; omega
    refine spec_bind (Refine.Mldsa.add_spec a c (ea ▸ ZMod.val_lt _) lc) fun d ⟨ld, hd⟩ => ?_
    step as ⟨old, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun n => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, Refine.Moulin.Steer.set_get _ _ _ _ (by omega)]
    split <;> rename_i f
    · obtain rfl : n = ⟨i.val, hi⟩ := Fin.ext f
      rw [if_pos (Nat.lt_succ_self _), ← ZMod.val_natCast_of_lt ld, hd, ea, ZMod.natCast_zmod_val, ← Int.cast_natCast c.val, hc, ec, eb]
      rw [show ((z ⟨i.val, hi⟩ % (Common.q : ℕ) : ℤ) : Common.Fq) = z ⟨i.val, hi⟩ from ZMod.intCast_mod _ _, Common.modq, Common.modq,
        Pi.add_apply, Int.cast_add]
    · rw [h2 n]; exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.picked_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, below_get.2 ⟨h1, fun i => by rw [h2 i, if_pos (by simp [ls])]⟩⟩
/-- The choice of moulin-core's claims is pickOn. -/
theorem steer_eq (A : Mat) (μ : Bytes) (v : Digits) :
    Refine.Moulin.Steer.steerOf _root_.Moulin.Proof.Class.c32.row H A μ v = (pickOn A μ v).map fun x => ⟨x.offset, x.ct, x.c⟩ := by
  have e1 : _root_.Moulin.Proof.least _root_.Moulin.Proof.Class.c32.row A v = Moulin.ranked A v := rfl
  have e2 : ∀ k, _root_.Moulin.Proof.moved A v k = Moulin.offsetBy A v k := fun _ => rfl
  have e3 : _root_.Moulin.Proof.bucket = Moulin.bucket := rfl
  have e4 : _root_.Moulin.Proof.first = Moulin.firstPassing := rfl
  simp only [pickOn, Option.map_map, Refine.Moulin.Steer.steerOf, Refine.Moulin.Steer.tildeAt, Function.comp_def, Moulin.hashPoint,
    _root_.Moulin.Proof.points, e1, e2, e3, e4, funext (Refine.Moulin.Steer.chalAt.eq_1 _ H A μ v)]
theorem picked_spec {aes} (hX : Real X aes) (g : Group) (hg : GroupOn Served g) (t) (μ d₁ : Digest) (κ : Slice U8) (i : Usize) (w : Slice U16) (W y)
    (ht : HasTable t g) (hw : IsDigits w.val W) (hy : shiftOf (bytes κ.val) (bytes d₁.val) i.val = some y) :
    view.picked (g, t) (μ, κ, d₁) i w ⦃ r => Option.Rel IsChosen r (chosen (matrix g) (bytes μ.val) W y) ⦄ := by
  simp only [view.picked]
  refine spec_bind (shift_spec κ d₁ i y hy) fun s hs => spec_bind (times_spec g hg _ _ ((deref_val s).symm ▸ hs)) fun v hv => ?_
  refine spec_bind (phases_spec _ _ ((deref_val v).symm ▸ hv)) fun m hm => spec_bind (add_phases_spec w m W _ hw hm) fun m' hm' => ?_
  have ph := Refine.Moulin.Steer.phased_of_below (l := m'.deref.val) ((deref_val m').symm ▸ hm')
  refine spec_bind (Refine.Moulin.Steer.steer_spec (r := _root_.Moulin.Proof.Class.c32.row) ht rfl (near := view.MARGIN)
    (by unfold view.MARGIN; rfl) μ _ ph) fun o ho => ?_
  rw [show X.toMoulinCore.H = H by rw [hX.hashes]; rfl, steer_eq] at ho
  rw [chosen]
  generalize pickOn _ _ _ = z at ho
  cases z with
  | none =>
    cases ho
    simp only [branch_none, from_residual_eq, bind_tc_ok]
    exact (spec_ok _).2 Option.Rel.none
  | some z =>
    cases ho with | some hp =>
    rename_i p
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (Refine.Moulin.Steer.shift_spec p z.offset hp.1) fun off hoff => spec_bind (add_offset_spec s off y _ hs hoff) fun r hr => ?_
    exact (spec_ok _).2 (Option.Rel.some ⟨hr, hp⟩)
theorem lane_weight_on (p : Profile) (s j : Usize) (hp : Served p) (hs : s.val < lanes p) (hj : j.val < 32) :
    view.lane_weight p s j ⦃ r => IsQ r (laneWeight p s.val j.val) ⦄ := by
  have hl : lanes p ≤ 17 := by have := hp.lanes_le; omega
  have big := usize_big
  unfold view.lane_weight
  refine spec_bind (lanes_val hp.toTabled) fun n hn => ?_
  have h : view.lane_weight_loop ⟨0#usize, n⟩ s j 1#u32 1#u32 ⦃ r => IsQ r.1 (∏ o ∈ (Finset.range (lanes p)).filter (· ≠ s.val), (pointQ j.val + (o + 1 : ℕ))) ∧
      IsQ r.2 (∏ o ∈ (Finset.range (lanes p)).filter (· ≠ s.val), ((o : Fq) - s.val)) ⦄ := by
    unfold view.lane_weight_loop
    refine index_loop _ (fun k r => IsQ r.1 (∏ o ∈ (Finset.range k).filter (· ≠ s.val), (pointQ j.val + (o + 1 : ℕ))) ∧
      IsQ r.2 (∏ o ∈ (Finset.range k).filter (· ≠ s.val), ((o : Fq) - s.val))) _ _ _ _ (by simp)
      ⟨by simpa using Residue.isQ_one, by simpa using Residue.isQ_one⟩ ?_ ?_
    · rintro o it it' ⟨a, b⟩ ho e ⟨ha, hb⟩
      simp only [view.lane_weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [Residue.prod_filter_succ, Residue.prod_filter_succ]
      split <;> rename_i c
      · have c : o.val ≠ s.val := by scalar_tac
        rw [if_pos c, if_pos c]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        simp only [lift, bind_tc_ok]
        have cast : ∀ u : Usize, u.val < 100 → IsQ (UScalar.cast .U32 u) (u.val : ℕ) := fun u hu =>
          Residue.isQ_of_val (by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)) (by show _ < 8380417; omega)
        refine spec_bind (mulQ_spec _ _ ha (cast y (by omega))) fun a' ha' => ?_
        refine spec_bind (subQ_spec _ _ (cast o (by omega)) (cast s (by omega))) fun d hd => ?_
        refine spec_bind (mulQ_spec _ _ hb hd) fun b' hb' => (spec_ok _).2 ⟨_, rfl, ?_, hb'⟩
        convert ha' using 2
        rw [ey, ex, pointQ]; push_cast; ring
      · have c : ¬ o.val ≠ s.val := by scalar_tac
        rw [if_neg c, if_neg c, mul_one, mul_one]
        exact (spec_ok _).2 ⟨_, rfl, ha, hb⟩
    · rintro it it' ⟨a, b⟩ e h
      simp only [view.lane_weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (Residue.inverseQ_spec' b hb) fun i hi => spec_mono (mulQ_spec _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [laneWeight, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Finset.filter_ne']
  exact Finset.prod_congr rfl fun u _ => by rw [Ring.inverse_eq_inv']

@[step] theorem lane_weight_spec (p : Profile) (s j : Usize) (hp : Listed p) (hs : s.val < lanes p) (hj : j.val < 32) :
    view.lane_weight p s j ⦃ r => IsQ r (laneWeight p s.val j.val) ⦄ := lane_weight_on p s j hp.served hs hj
end Refine.Frazil.Proof
