import Refine.Freshet.Proof.Prepare.Shape
import Refine.Freshet.Proof.Decode
/-! # spares.rs: the constants of the slots and the nearest polynomial -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (sidx vidx srange sfrom sto vto vpush add_q sub_q mul_q fq_get nats_get fq_length fq_append fq_drop fq_cut)

theorem gaps_spec (p : Slice U32) (l : U32) (hp : Red p.val) (hl : l.val < q) :
    spares.Slots.new_loop0_loop0 ⟨0#usize, p.len⟩ p l 1#u32 ⦃ r => r.val < q ∧
      (r.val : Fq) = ∏ u ∈ Finset.range p.val.length, ((l.val : Fq) - (fq p.val)[u]!) ⦄ := by
  unfold spares.Slots.new_loop0_loop0
  refine index_loop _ (fun k (r : U32) => r.val < q ∧ (r.val : Fq) = ∏ u ∈ Finset.range k, ((l.val : Fq) - (fq p.val)[u]!))
    _ 0#usize p.len _ (by simp) ⟨by decide, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2⟩
    have hj : j.val < p.val.length := by simpa using hj
    unfold spares.Slots.new_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step with sidx as ⟨u, eu⟩
    step with sub_q l u hl (eu ▸ hp.get _) as ⟨d, d1, d2⟩
    step with mul_q r d r1 d1 as ⟨y, y1, y2⟩
    exact ⟨_, rfl, y1, by rw [y2, r2, d2, Finset.prod_range_succ, fq_get, eu]⟩
  · rintro it it' r e hr
    unfold spares.Slots.new_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
@[step] theorem slots_new_spec (h : GroupIs grp g) : spares.Slots.new grp ⦃ r => SlotsAre g r ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  obtain ⟨z1, -, -, -, -, -, -, -, z2, -⟩ := h.setting.ok.sizes
  have big := usize_big
  have hn := h.setting.n
  have lp : (slotPoints g.s).length = g.s.slots := by simp [slotPoints]
  unfold spares.Slots.new spares.Slots.new_loop0
  apply spec_bind (high_base_spec h 1#usize (mem_parties.2 ⟨le_rfl, by show 1 ≤ _; omega⟩))
  rintro v ⟨v1, v2, v3⟩
  apply spec_bind (vto v _ (by rw [h.setting.slots]; omega))
  rintro p ⟨ep, lp'⟩
  have rp : Red p.val := ep ▸ v1.take _
  have fp : fq p.val = slotPoints g.s := by
    rw [ep, Refine.RangeKeys.fq_take, v2, h.setting.slots, Group.highBase, List.take_left' lp]
  simp only [lift, bind_tc_ok]
  have cn : (UScalar.cast .U32 grp.setting.n).val = g.s.n := by rw [UScalar.cast_val_eq, hn]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨m, em⟩
  let I (k : ℕ) (s : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U32) : Prop := AllRed s.1.val ∧ Red s.2.val ∧
    rowsOf s.1.val = ((List.range' 1 k).map fun l : ℕ => lagrange (slotPoints g.s) l) ∧
    fq s.2.val = (List.range' 1 k).map fun l : ℕ => (∏ u ∈ Finset.range g.s.slots, ((l : Fq) - slot u))⁻¹
  apply spec_bind (span_loop steps32 _ (fun k => I (k - 1)) (I g.s.n) 1#u32 m _ ⟨by simp [AllRed], by simp, rfl, rfl⟩ ?_ ?_)
  · rintro ⟨a, b⟩ hab
    exact (spec_ok _).2 hab
  · rintro l it it' ⟨a, b⟩ h1 h2 e ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4
    have h1 : 1 ≤ l.val := h1
    have lq : l.val < q := by rw [Refine.RangeKeys.q_val]; omega
    have la : a.val.length = l.val - 1 := by simpa [rowsOf] using congrArg List.length i3
    have lb : b.val.length = l.val - 1 := by simpa using congrArg List.length i4
    unfold spares.Slots.new_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (gaps_spec p l rp lq)
    rintro y ⟨y1, y2⟩
    apply spec_bind (Refine.RangeKeys.lagrange_spec p l rp lq)
    rintro w ⟨w1, w2⟩
    apply spec_bind (vpush a w (by omega))
    rintro a' ⟨ea, -⟩
    apply spec_bind (Refine.RangeKeys.inverse_spec y y1)
    rintro c ⟨c1, c2⟩
    apply spec_bind (vpush b c (by omega))
    rintro b' ⟨eb, -⟩
    have next : List.range' 1 (l.val + 1 - 1) = List.range' 1 (l.val - 1) ++ [l.val] := by
      rw [show l.val + 1 - 1 = l.val - 1 + 1 by omega, Refine.RangeKeys.upto_succ, Nat.sub_add_cancel h1]
    refine (spec_ok _).2 (.inl ⟨_, rfl, fun r hr => ?_, eb ▸ i2.append fun z hz => List.mem_singleton.1 hz ▸ c1, ?_, ?_⟩)
    · rw [ea] at hr; exact (List.mem_append.1 hr).elim (i1 r) fun z => List.mem_singleton.1 z ▸ w1
    · rw [next, List.map_append, ← i3, ea, List.map_singleton, ← fp, ← w2]; simp [rowsOf]
    · rw [next, List.map_append, ← i4, eb, List.map_singleton, fq_append, Refine.RangeKeys.fq_cons, c2, y2, fp, lp', h.setting.slots,
        Finset.prod_congr rfl fun u hu => by rw [slotPoints, Refine.RangeKeys.range_map_get _ (Finset.mem_range.1 hu)]]
      rfl
  · rintro it it' ⟨a, b⟩ e hab
    unfold spares.Slots.new_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show max (1#u32).val m.val - 1 = g.s.n by scalar_tac] at hab⟩
@[step] theorem slots_sift_spec (h : GroupIs grp g) {t : spares.Slots} (ht : SlotsAre g t) (x y z : Slice U32) (fits : Slice Bool)
    (hx : g.s.Rising (nats x.val)) (hy : Red y.val) (hz : Red z.val) (ly : y.val.length = x.val.length) (lz : z.val.length = g.s.slots)
    (lf : fits.val.length = x.val.length) : t.sift grp x y z fits ⦃ r => r.val.length = x.val.length ∧
      ∀ k < x.val.length, r.val[k]! = true ↔ fits.val[k]! = true ∧ Meets g (nats x.val) (fq y.val) (fq z.val) k ⦄ := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  obtain ⟨s1, s2⟩ := h.setting.ok
  obtain ⟨z1, -, z3, -, -, -, z2, -⟩ := h.setting.ok.sizes
  have top : x.val.length ≤ Usize.max := x.property
  have l3 : t.weights.val.length = g.s.n := by simpa [rowsOf, Setting.parties] using congrArg List.length t3
  have l4 : t.scale.val.length = g.s.n := by simpa [Setting.parties] using congrArg List.length t4
  have within (j : ℕ) (hj : j < x.val.length) : 1 ≤ (x.val[j]!).val ∧ (x.val[j]!).val ≤ g.s.n := by
    rw [← nats_get]; exact hx.2 _ (Refine.QuorumLock.get_mem (by simpa using hj))
  have pts (j : ℕ) : (points (nats x.val))[j]! = ((x.val[j]!).val : Fq) := by rw [← Refine.RangeKeys.fq_eq_points, fq_get]
  let R (j : ℕ) : Fq := ((fq y.val)[j]! - inner (fq z.val) (lagrange (slotPoints g.s) (points (nats x.val))[j]!)) *
    (∏ u ∈ Finset.range g.s.slots, ((points (nats x.val))[j]! - slot u))⁻¹
  unfold spares.Slots.sift spares.Slots.sift_loop0 spares.Slots.sift_loop1
  apply spec_bind (Refine.RangeKeys.push_loop _ (fun j (w : U32) => w.val < q ∧ (w.val : Fq) = R j) x.len _ rfl ?_ ?_)
  · rintro rest ⟨lr, hr⟩
    rw [Slice.len_val] at lr hr
    have lr : rest.val.length = x.val.length := lr
    have r1 : Red rest.val := Refine.RangeKeys.red_of_get fun i hi => (hr i (hi.trans_eq lr)).1
    have r2 : fq rest.val = (List.range x.val.length).map R := Refine.RangeKeys.fq_eq_map lr fun i hi => (hr i hi).2
    have hf := h.setting.f
    step as ⟨d, ed⟩
    apply spec_bind (nearest_spec h.setting x rest.deref d (hx.1.imp ne_of_lt) (fun a ha => mem_parties.2 (hx.2 a ha))
      (by simpa using lr) (by simpa using r1) (by omega))
    rintro found ⟨f1, f2⟩
    rw [deref_val, ed, hf] at f1
    have meets (k : ℕ) : Meets g (nats x.val) (fq y.val) (fq z.val) k ↔
        ∃ p ∈ found, (polyOf p.val).eval ((x.val[k]!).val : Fq) = (rest.val[k]!).val := by
      rw [Meets, nats_length, ← r2, ← f1, pts, fq_get]; simp
    simp only [meets]
    refine index_loop _ (fun k (s : Slice Bool × Option (alloc.vec.Vec U32)) => s.2 = found ∧ s.1.val.length = x.val.length ∧
      (∀ i < k, s.1.val[i]! = true ↔ fits.val[i]! = true ∧ ∃ p ∈ found, (polyOf p.val).eval ((x.val[i]!).val : Fq) = (rest.val[i]!).val) ∧
      ∀ i, k ≤ i → s.1.val[i]! = fits.val[i]!) _ 0#usize x.len _ (by simp) ⟨rfl, lf, by simp, by simp⟩ ?_ ?_
    · rintro j it it' ⟨s, o⟩ hj e ⟨rfl, i1, i2, i3⟩
      dsimp only at i1 i2 i3
      have hj : j.val < x.val.length := by simpa using hj
      have next (b : Bool) (s' : Slice Bool) (es : s'.val = s.val.set j.val b) (hb : b = true ↔ fits.val[j.val]! = true ∧
          ∃ p ∈ o, (polyOf p.val).eval ((x.val[j.val]!).val : Fq) = (rest.val[j.val]!).val) : s'.val.length = x.val.length ∧
          (∀ i < j.val + 1, s'.val[i]! = true ↔ fits.val[i]! = true ∧
            ∃ p ∈ o, (polyOf p.val).eval ((x.val[i]!).val : Fq) = (rest.val[i]!).val) ∧
          ∀ i, j.val + 1 ≤ i → s'.val[i]! = fits.val[i]! := by
        have ne (i : ℕ) (c : i ≠ j.val) : s'.val[i]! = s.val[i]! := by
          simp [es, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c.symm]
        refine ⟨by simp [es, i1], fun i hi => ?_, fun i hi => by rw [ne i (by omega), i3 i (by omega)]⟩
        by_cases c : i = j.val
        · rw [c, ← hb]; simp [es, i1, hj]
        · rw [ne i c]; exact i2 i (by omega)
      unfold spares.Slots.sift_loop1.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      rcases o with _ | p
      · step as ⟨s', es⟩
        exact ⟨_, rfl, rfl, next false s' (by simp [es]) (by simp)⟩
      · step with sidx as ⟨b, eb⟩
        rw [i3 _ le_rfl] at eb
        apply spec_bind (Pₘ := fun c : Bool => c = true ↔ fits.val[j.val]! = true ∧
          (polyOf p.val).eval ((x.val[j.val]!).val : Fq) = (rest.val[j.val]!).val)
        · split
          · step with sidx as ⟨u, eu⟩
            have := within _ hj
            apply spec_bind (evaluate_spec p.deref u (by simpa using (f2 p rfl).1) (by rw [eu, Refine.RangeKeys.q_val]; omega))
            rintro w ⟨w1, w2⟩
            apply spec_bind (vidx rest j (by omega))
            intro c ec
            refine (spec_ok _).2 ?_
            rw [← eb, ← eu, ← deref_val p, ← w2, ← ec, Refine.RangeKeys.cast_inj w1 (ec ▸ r1.get _), decide_eq_true_iff, and_iff_right ‹_›]
            exact ⟨fun c => c ▸ rfl, UScalar.eq_of_val_eq⟩
          · exact (spec_ok _).2 ⟨nofun, fun c => absurd (eb ▸ c.1) ‹_›⟩
        · intro c hc
          step as ⟨s', es⟩
          exact ⟨_, rfl, rfl, next c s' (by simp [es]) (by simpa using hc)⟩
    · rintro it it' ⟨s, o⟩ e ⟨-, i1, i2, -⟩
      unfold spares.Slots.sift_loop1.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, i1, i2⟩
  · intro j it it' r hj e lr
    have hj : j.val < x.val.length := by simpa using hj
    obtain ⟨w1, w2⟩ := within _ hj
    unfold spares.Slots.sift_loop0.body
    simp only [e, bind_tc_ok, lift]
    step with sidx as ⟨u, eu⟩
    rw [← eu] at w1 w2
    have cu : (UScalar.cast .Usize u).val = u.val := by simp
    step as ⟨l, el⟩
    rw [cu] at el
    step with sidx as ⟨v, ev⟩
    apply spec_bind (vidx t.weights l (by omega))
    intro w ew
    have fw : fq w.val = lagrange (slotPoints g.s) u.val := by
      rw [ew, ← Refine.RangeKeys.rowsOf_row, t3, el]; exact Refine.RangeKeys.upto_get _ w1 w2
    have lw : w.val.length = g.s.slots := by simpa [slotPoints] using congrArg List.length fw
    apply spec_bind (Refine.RangeKeys.inner_spec z w.deref hz (by rw [deref_val, ew]; exact t1.row _) (by rw [deref_val]; omega) (by omega))
    rintro a ⟨a1, a2⟩
    step with sub_q v a (ev ▸ hy.get _) a1 as ⟨b, b1, b2⟩
    apply spec_bind (vidx t.scale l (by omega))
    intro c ec
    step with mul_q b c b1 (ec ▸ t2.get _) as ⟨m, m1, m2⟩
    apply spec_bind (vpush r m (by omega))
    rintro r' ⟨er, -⟩
    refine (spec_ok _).2 ⟨m, r', m1, ?_, er, rfl⟩
    rw [m2, b2, a2, deref_val, fw, ec, ← fq_get, t4, el, ev, ← fq_get]
    simp only [R, pts, ← eu]
    exact congrArg _ (Refine.RangeKeys.upto_get _ w1 w2)
  · intro it it' r e
    unfold spares.Slots.sift_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare
