import Refine.SeedEngineFirm.Proof.Prove.Lanes
import Refine.SeedEngineFirm.Proof.Prove.Piles
/-! # The weights of grids -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem along_spec (W : Words64) {v : Slice U32} {x} (hv : Are low resS v.val x) (hx : x.length < 2 ^ 32) (a step count : Usize) (hc : count.val ≤ 26)
    (h : ∀ c < count.val, a.val + c * step.val < x.length) : check.prove.along v a step count ⦃ r =>
      IsP26 r (∑ k ∈ range count.val, genP ^ k * inP (x.getD (a.val + k * step.val) 0)) ⦄ := by
  unfold check.prove.along check.prove.along_loop
  refine spec_bind (fill_loop _ (fun k c => IsS c (x.getD (a.val + k * step.val) 0)) _ _ _ (by simp) hc ?_
    fun it it' x e => by simp [check.prove.along_loop.body, e]) fun r hr => (spec_ok _).2 ?_
  · intro i it it' u _ hi e _ _
    have := h _ hi
    simp only [check.prove.along_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_ok W _ _ (by omega)) fun j ej => spec_bind (add_ok W _ _ (by omega)) fun l el => ?_
    refine spec_bind (slice_is hv l (by rw [hv.length]; omega)) fun c hc' => spec_bind (Array.update_spec u i c (by simp; omega)) fun w ew => ?_
    exact (spec_ok _).2 ⟨c, by rwa [el, ej] at hc', by rw [ew]⟩
  refine isP26_of (fun k => if k < count.val then x.getD (a.val + k * step.val) 0 else 0) (fun k hk => ?_) ?_
  · split
    · next c => exact hr.1 k (by simp) c
    · next c => rw [hr.2 k (.inr (by omega)), Array.repeat_val, getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]; exact isS_zero
  · rw [← sum_subset (range_subset_range.2 hc) fun k _ c => by rw [if_neg (by simpa using c), inP_zero, zero_mul]]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk), mul_comm]

variable (W : Words64) {g : check.prove.Grid} {y : Grid} {n : ℕ} (h : IsGrid g y) (ok : y.Ok n)
  (hs : y.left.length + y.right.length + y.lin.length + n < cap)
/-- The entries of the two joined sides. -/
def Grid.leftAt (y : Grid) (w : List P26) (n : ℕ) : P26 := ∑ r ∈ range y.rows, w.getD (r * y.outer + n % y.outer) 0 *
  inP (y.left.getD ((r * y.inner + n / y.outer) * y.outer + n % y.outer) 0)
def Grid.rightAt (y : Grid) (n : ℕ) : P26 := ∑ k ∈ range y.cols, genP ^ k * inP (y.right.getD ((k * y.inner + n / y.outer) * y.outer + n % y.outer) 0)
include W h ok hs
theorem weighed_spec {s : Slice fp.P} {w} (hw : Are fieldP.good fieldP.el s.val w) (lw : w.length = y.rows * y.outer) (b o : Usize)
    (hb : b.val < y.inner) (ho : o.val < y.outer) : check.prove.Grid.weighed g s b o ⦃ r => IsP26 r (y.leftAt w (b.val * y.outer + o.val)) ⦄ := by
  obtain ⟨s0, s1, s2, s3⟩ := h.size
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have ⟨o1, o2, o3, o4, o5, o6, _⟩ := ok
  have terms : fp.TERMS.val = 128 := by unfold fp.TERMS; rfl
  unfold cap at hs
  unfold check.prove.Grid.weighed check.prove.Grid.weighed_loop
  refine spec_bind fp.Sum.default_spec fun x hx => spec_bind s0 fun outer eo => spec_bind s1 fun rows er => spec_bind s3 fun inner ei => ?_
  rw [Grid.leftAt, (place_div ho).1, (place_div ho).2]
  refine spec_bind (index_loop _ (fun k u => IsSumP u ((k % 128 + 1) * 2 ^ 20) (∑ r ∈ range k, w.getD (r * y.outer + o.val) 0 *
    inP (y.left.getD ((r * y.inner + b.val) * y.outer + o.val) 0))) (fun u => ∃ B, IsSumP u B (∑ r ∈ range rows.val, w.getD (r * y.outer + o.val) 0 *
    inP (y.left.getD ((r * y.inner + b.val) * y.outer + o.val) 0))) _ _ _ (by simp) (hx.mono (by simp)) ?_ ?_) ?_
  · intro r it it' u hr e hu
    rw [er] at hr
    simp only [check.prove.Grid.weighed_loop.body, e, bind_tc_ok]
    refine block_ok W hr (ei ▸ hb) (by omega) (by rw [eo, ei]; omega) fun i2 e2 b2 => ?_
    rw [eo, ei] at e2 b2
    refine spec_bind (add_ok W _ _ (by omega)) fun i3 e3 => spec_bind (vec_at (good := low) h.2.1 i3 (by omega)) fun a ha => ?_
    have p1 := place_lt' hr ho
    have p2 : y.rows * y.outer ≤ y.rows * y.cols * y.outer := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ o2)
    refine spec_bind (mul_ok W _ _ (by rw [eo]; omega)) fun i5 e5 => spec_bind (add_ok W _ _ (by rw [e5, eo]; omega)) fun i6 e6 => ?_
    rw [e5, eo] at e6
    refine spec_bind (slice_is hw i6 (by rw [hw.length]; omega)) fun p hp => ?_
    have m := Nat.mod_lt r.val (show 0 < 128 by omega)
    refine spec_bind (fp.Sum.add_shifted_spec u a 0#usize p hu ha.1 (by simp) hp.1 (by omega)) fun x1 h1 => ?_
    have h1 : IsSumP x1 ((r.val % 128 + 1) * 2 ^ 20 + 2 ^ 20) (∑ r ∈ range (r.val + 1), w.getD (r * y.outer + o.val) 0 *
        inP (y.left.getD ((r * y.inner + b.val) * y.outer + o.val) 0)) := by
      rw [sum_range_succ, ← e6, ← e2, ← e3, ← ha.2, ← hp.2, mul_comm (fieldP.el p)]
      simpa [fieldP] using h1
    refine spec_bind (add_ok W _ _ (by have := Nat.le_mul_of_pos_right y.rows o1; simp; omega)) fun i7 e7 => ?_
    refine spec_bind (Usize.rem_spec _ (by omega)) fun i8 e8 => ?_
    rw [terms, e7] at e8
    split
    · next k =>
      refine spec_bind (fp.Sum.reduce_spec x1 h1) fun held hh => spec_bind fp.Sum.default_spec fun x2 h2 => ?_
      refine spec_bind (fp.Sum.add_shifted_spec x2 1#u32 0#usize held h2 (by simp) (by simp) hh.1 (by omega)) fun x3 h3 => ?_
      rw [isS_one.2, inP_one, hh.2] at h3
      exact (spec_ok _).2 ⟨_, rfl, IsSumP.mono (by simpa using h3) (by omega)⟩
    · next k =>
      have : i8.val ≠ 0 := fun c => k (UScalar.eq_of_val_eq (by simpa using c))
      exact (spec_ok _).2 ⟨_, rfl, h1.mono (by simp at e8; omega)⟩
  · intro it it' u e hu
    simp only [check.prove.Grid.weighed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, _, hu⟩
  rintro u ⟨B, hu⟩
  refine spec_bind (fp.Sum.reduce_spec u hu) fun r hr => spec_bind (spec_mono fp.Sum.default_spec fun _ _ => trivial) fun _ _ => ?_
  exact (spec_ok _).2 (er ▸ hr)
/-- The pile with m entries of the sides. -/
def Sided (y : Grid) (w : List P26) (c : check.prove.Pile fp.P) (p : Parts P26) (m : ℕ) (u : check.prove.Pile fp.P) : Prop :=
  Are fieldP.good fieldP.el u.x.val (p.xw ++ (List.range m).map (y.leftAt w)) ∧
  Are fieldP.good fieldP.el u.y.val (p.yw ++ (List.range m).map y.rightAt) ∧ u.z = c.z
theorem term_spec {v : alloc.vec.Vec fp.P} {w c p} (hw : Are fieldP.good fieldP.el v.val w) (lw : w.length = y.rows * y.outer)
    (hl : p.xw.length + y.inner * y.outer < 2 ^ 39) (hp : p.xw.length = p.yw.length) {outer cols inner b : Usize} (eo : outer.val = y.outer)
    (ec : cols.val = y.cols) (ei : inner.val = y.inner) (hb : b.val < y.inner) (u) (hu : Sided y w c p (b.val * y.outer) u) :
    check.prove.Grid.weigh_loop0_loop0 ⟨0#usize, outer⟩ g.sizes g.left g.right g.lin g.ends g.reads u outer cols inner v b ⦃ r =>
      Sided y w c p ((b.val + 1) * y.outer) r ⦄ := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have ⟨o1, o2, o3, o4, o5, o6, _⟩ := ok
  have := umax W
  unfold check.prove.Grid.weigh_loop0_loop0
  refine index_loop _ (fun k r => Sided y w c p (b.val * y.outer + k) r) _ _ _ _ (by simp) hu ?_ ?_
  · intro o it it' r ho e ⟨g1, g2, g3⟩
    rw [eo] at ho
    have p1 := place_lt' hb ho
    simp only [check.prove.Grid.weigh_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (mul_ok W _ _ (by rw [eo]; omega)) fun i e0 => spec_bind (add_ok W _ _ (by rw [e0, eo]; omega)) fun i1 e1 => ?_
    refine spec_bind (mul_ok W _ _ (by rw [eo, ei]; omega)) fun i2 e2 => ?_
    rw [e0, eo] at e1; rw [eo, ei] at e2
    refine spec_bind (along_spec W (x := y.right) (by rw [deref_val]; exact h.2.2.1) (by unfold cap at hs; omega) i1 i2 cols (by omega) fun k hk => ?_)
      fun a ha => spec_bind (weighed_spec W h ok hs (s := v.deref) (by rwa [deref_val]) lw b o hb ho) fun a' ha' => ?_
    · rw [e2, o5, Nat.mul_assoc, Nat.add_comm]; exact place_lt' (ec ▸ hk) (by omega)
    have := g1.length; have := g2.length
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at *; omega)) fun x ex => spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at *; omega))
      fun x' ex' => spec_bind ((levelsP W).whole.wipe _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, g3⟩
    · dsimp only; rw [ex, ← Nat.add_assoc, List.range_succ, List.map_append, ← List.append_assoc]; exact g1.push ha'
    · dsimp only; rw [ex', ← Nat.add_assoc, List.range_succ, List.map_append, ← List.append_assoc]
      refine g2.push ⟨ha.1, ha.2.trans ?_⟩
      rw [Grid.rightAt, (place_div ho).1, (place_div ho).2, ec, e1, e2]
      exact sum_congr rfl fun k _ => by congr 3; ring
  · intro it it' r e hr
    simp only [check.prove.Grid.weigh_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [eo, ← Nat.succ_mul] at hr⟩
theorem grid_weigh {c p st t i w j} (hc : IsPile fieldP c p) (hl : p.xw.length + y.inner * y.outer < 2 ^ 39) (g' : Gives st t i)
    (e : checkP.draw t (y.rows * y.outer) i = some (w, j)) :
    check.prove.Grid.weigh g st c ⦃ st' c' => IsPile fieldP c' (y.weigh w p) ∧ Gives st' t j ⦄ := by
  obtain ⟨s0, s1, s2, s3⟩ := h.size
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have ⟨o1, o2, o3, o4, o5, o6, _⟩ := ok
  obtain ⟨xs, ys, hx, hy, hz, m1, m2⟩ := hc
  have p2 : y.rows * y.outer ≤ y.rows * y.cols * y.outer := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ o2)
  have hs' := hs
  unfold cap at hs'
  unfold check.prove.Grid.weigh check.prove.Grid.weigh_loop0 check.prove.Grid.weigh_loop1
  refine spec_bind s0 fun outer eo => spec_bind s1 fun rows er => spec_bind s2 fun cols ec => spec_bind s3 fun inner ei => ?_
  refine spec_bind (mul_ok W _ _ (by rw [er, eo]; omega)) fun m em => ?_
  rw [er, eo] at em
  refine spec_bind (draw_new (levelsP W) m (by omega) g' (em ▸ e)) ?_
  rintro ⟨st', v⟩ ⟨hv, lv, g''⟩
  have lw : w.length = y.rows * y.outer := by rw [← hv.length, lv, em]
  refine spec_bind (index_loop _ (fun k r => Sided y w c p (k * y.outer) r) (Sided y w c p (y.inner * y.outer)) _ _ _ (by simp)
    ⟨by simpa using show Are _ _ _ _ from hx, by simpa using show Are _ _ _ _ from hy, rfl⟩ ?_ ?_) fun u ⟨g1, g2, g3⟩ => ?_
  · intro b it it' r hb e hr
    simp only [check.prove.Grid.weigh_loop0.body, e, bind_tc_ok]
    exact spec_bind (term_spec W h ok hs hv lw hl m1 eo ec ei (ei ▸ hb) r hr) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'⟩
  · intro it it' r e hr
    simp only [check.prove.Grid.weigh_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ei ▸ hr⟩
  refine spec_bind (mul_ok W _ _ (by rw [er, eo]; omega)) fun m' em' => ?_
  rw [er, eo] at em'
  refine spec_bind (index_loop _ (fun k r => r.x = u.x ∧ r.y = u.y ∧ IsP26 r.z (p.z - ∑ n ∈ range k, w.getD n 0 *
      ∑ k ∈ range y.cols, genP ^ k * inP (y.lin.getD ((n / y.outer * y.cols + k) * y.outer + n % y.outer) 0)))
    (fun r => r.x = u.x ∧ r.y = u.y ∧ IsP26 r.z (y.weigh w p).z) _ _ _ (by simp) ⟨rfl, rfl, by simpa [g3] using show IsP26 _ _ from hz⟩ ?_ ?_) ?_
  · intro n it it' r hn e ⟨k1, k2, k3⟩
    rw [em'] at hn
    have q1 : n.val / y.outer < y.rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have q2 := Nat.mod_lt n.val o1
    have q3 (k) (hk : k < y.cols) : (n.val / y.outer * y.cols + k) * y.outer + n.val % y.outer < y.lin.length :=
      o6 ▸ place_lt' (place_lt' q1 hk) q2
    have q4 := q3 0 o2
    have q5 := Nat.le_mul_of_pos_right (n.val / y.outer * y.cols) o1
    rw [Nat.add_zero] at q4
    simp only [check.prove.Grid.weigh_loop1.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec _ (by omega)) fun i1 e1 => spec_bind (mul_ok W _ _ (by rw [e1, eo, ec]; omega)) fun i2 e2 => ?_
    rw [e1, eo, ec] at e2
    refine spec_bind (mul_ok W _ _ (by rw [e2, eo]; omega)) fun i3 e3 => spec_bind (Usize.rem_spec _ (by omega)) fun i4 e4 => ?_
    rw [e2, eo] at e3; rw [eo] at e4
    refine spec_bind (add_ok W _ _ (by omega)) fun i5 e5 => ?_
    have q6 (k) : i5.val + k * outer.val = (n.val / y.outer * y.cols + k) * y.outer + n.val % y.outer := by rw [e5, e3, e4, eo]; ring
    refine spec_bind (along_spec W (x := y.lin) (by rw [deref_val]; exact h.2.2.2.1) (by omega) i5 outer cols (by omega)
      fun k hk => q6 k ▸ q3 k (ec ▸ hk)) fun a ha => spec_bind (vec_at hv n (by omega)) fun b hb => ?_
    refine spec_bind (fp.P.times_spec b a hb.1 ha.1) fun d hd => spec_bind (fp.P.minus_spec r.z d k3.1 hd.1) fun z hz' => ?_
    refine spec_bind ((levelsP W).whole.wipe _) fun _ _ => (spec_ok _).2 ⟨_, rfl, k1, k2, hz'.1, hz'.2.trans ?_⟩
    rw [k3.2, hd.2, ha.2, show elP b = _ from hb.2, sum_range_succ, sub_sub, ec]
    simp only [q6]
  · intro it it' r e hr
    simp only [check.prove.Grid.weigh_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [em'] at hr⟩
  rintro r ⟨k1, k2, k3⟩
  exact (spec_ok _).2 ⟨⟨xs, ys, k1 ▸ g1, k2 ▸ g2, k3, by simp [Grid.weigh, m1], by simp [Grid.weigh]; omega⟩, g''⟩

end Refine.SeedEngineFirm.Prove
