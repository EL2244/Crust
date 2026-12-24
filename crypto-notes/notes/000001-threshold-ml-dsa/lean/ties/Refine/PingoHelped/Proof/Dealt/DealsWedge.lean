import Refine.PingoHelped.Proof.Dealt.DealsFinite
/-! # Wedge::new returns, and what a member of U reads -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem sz32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem one_shl (i : Usize) (h : i.val < 31) : (1#u32 <<< i : Result U32) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have nb : UScalarTy.U32.numBits = 32 := rfl
  have : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftLeft_eq, sz32]; simp; omega
theorem bit_zero (s t : U32) (i : ℕ) (h : t.val = s.val >>> i) : (t &&& 1#u32) = 0#u32 ↔ s.val.testBit i = false := by
  rw [show (t &&& 1#u32) = 0#u32 ↔ (t &&& 1#u32).val = 0 from ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩, UScalar.val_and, h,
    Nat.testBit, Nat.and_comm]; simp
theorem rev_eq (a b : Usize) : core.iter.traits.iterator.Iterator.rev.trait_default (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨a, b⟩ = ok ⟨⟨a, b⟩⟩ := rfl

theorem table_returns (hw : Words64) (k : Usize) (hk : k.val ≤ 5) : wedge.Table.new 24#usize 11#usize k ⦃ _ => True ⦄ := by
  have m := hw.max
  have nb : UScalarTy.U32.numBits = 32 := rfl
  have inner (mv : alloc.vec.Vec (U32 × U8)) (s : U32) (hs : s.val < 2 ^ 23) (hm : mv.length < 2 ^ 40) :
      wedge.Table.new_loop0_loop0 ⟨0#usize, 11#usize⟩ mv s ⦃ r => r.length ≤ mv.length + 11 ⦄ := by
    unfold wedge.Table.new_loop0_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec (U32 × U8)) => r.length ≤ mv.length + j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e h
      have hi : i.val < 11 := hi
      simp only [wedge.Table.new_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      split
      · step as ⟨b, hb⟩
        step with ones_is b as ⟨c, hc, _⟩
        step as ⟨o, ho⟩
        step with one_shl i (by omega) as ⟨d, hd⟩
        have : 2 ^ i.val < 2 ^ 23 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        step with rank_is hw (s ||| d) (by rw [UScalar.val_or]; exact (Nat.or_lt_two_pow hs (hd ▸ this)).trans (by norm_num)) as ⟨x, _⟩
        have : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (hi.trans (by decide))
        have : (UScalar.cast .U8 o).val = o.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [ho]; simp; omega)
        step as ⟨y, hy⟩
        step as ⟨z, hz⟩
        step as ⟨r', hr⟩
        exact ⟨r', rfl, by simp [hr]; scalar_tac⟩
      · exact (spec_ok _).2 ⟨r, rfl, by omega⟩
    · intro it it' r e h
      simpa [wedge.Table.new_loop0_loop0.body, e] using h
  have outer (n : Usize) (s : U32) (a b) (ha : a.length = 0) (hb : b.length = 0) (hn : n.val < 2 ^ 20) (hs : ∀ j < n.val, nx^[j] s.val < 2 ^ 23) :
      wedge.Table.new_loop0 ⟨0#usize, n⟩ 11#usize a b s ⦃ r => r.1.length ≤ n.val ⦄ := by
    unfold wedge.Table.new_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U8) × U32) => r.1.length = j ∧ r.2.1.length ≤ 11 * j ∧ r.2.2.val = nx^[j] s.val)
      _ _ _ _ (by simp) ⟨ha, by simp [hb], rfl⟩ ?_ ?_
    · rintro i it it' ⟨x, y, z⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have := hs _ hi
      simp only [wedge.Table.new_loop0.body, e, bind_tc_ok, lift]
      step as ⟨x', hx⟩
      step with inner y z (by omega) (by omega) as ⟨y', hy⟩
      step with next_is z (by omega) as ⟨z', hz⟩
      exact ⟨_, rfl, by simp [hx]; exact h1, by dsimp only; omega, by rw [Function.iterate_succ_apply', ← h3]; exact hz⟩
    · rintro it it' ⟨x, y, z⟩ e ⟨h1, -⟩
      simp only [wedge.Table.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1.le⟩
  unfold wedge.Table.new
  by_cases c : k = 0#usize
  · simp only [c, if_true, bind_tc_ok, lift]
    step as ⟨i, _⟩
    step as ⟨j, _⟩
    step with outer 0#usize 0#u32 (alloc.vec.Vec.with_capacity _ i) (alloc.vec.Vec.with_capacity _ j) rfl rfl (by simp) (by simp) as ⟨x, y, h⟩
    step*
  · have z : k.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
    simp only [c, if_false, bind_tc_ok, lift]
    have a1 : (do let i ← 24#usize - 1#usize; let i1 ← k - 1#usize; wedge.choose i i1 : Result Usize) ⦃ r => r.val = Nat.choose 23 (k.val - 1) ⦄ := by
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with choose_is a b (by omega) (by omega) as ⟨n, hn⟩
      rw [hn, ha, hb]
    refine spec_bind a1 fun n hn => ?_
    have : n.val < 2 ^ 20 := by
      have : ∀ j < 5, Nat.choose 23 j < 2 ^ 20 := by decide +kernel
      exact hn ▸ this _ (by omega)
    step as ⟨i, _⟩
    step as ⟨j, _⟩
    step as ⟨a, ha⟩
    step with one_shl a (by omega) as ⟨b, hb⟩
    have _ : 0 < 2 ^ a.val := by positivity
    step as ⟨s, hs⟩
    rw [hb, ha] at hs
    step with outer n s (alloc.vec.Vec.with_capacity _ i) (alloc.vec.Vec.with_capacity _ j) rfl rfl this (by rw [hn, hs]; exact small_iter _ _ (table_sets _ (by omega))) as ⟨x, y, h⟩
    step*

variable {C S R U : Type} (I : wedge.Cell C S R U) (G : S → Prop)
/-- The calls on scalars return, and keep G. -/
structure Closed : Prop where
  unit : I.UNIT ⦃ G ⦄
  origin : I.ORIGIN ⦃ _ => True ⦄
  point : ∀ q : Usize, q.val < 25 → I.point q ⦃ G ⦄
  neg : ∀ a, G a → I.neg a ⦃ _ => True ⦄
  gap : ∀ a b, G a → G b → I.gap a b ⦃ G ⦄
  product : ∀ a b, G a → G b → I.product a b ⦃ G ⦄
  inverse : ∀ a, G a → I.inverse a ⦃ G ⦄
  clone : ∀ x, I.PublicInst.coremarkerCopyInst.cloneInst.clone x = ok x
variable {I G} (h : Closed I G)
theorem all_set {l : List S} (hl : ∀ x ∈ l, G x) {y} (hy : G y) (i : ℕ) : ∀ x ∈ l.set i y, G x :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hl x) (· ▸ hy)
include h
theorem denominators_ok (xs : Slice S) (hx : ∀ x ∈ xs.val, G x) (hn : xs.length ≤ 25) :
    wedge.denominators I xs ⦃ r => r.length = xs.length ∧ ∀ x ∈ r.val, G x ⦄ := by
  have hn' : xs.val.length ≤ 25 := hn
  have inner (j : Usize) (hj : j.val < xs.length) (x) (gx : G x) : wedge.denominators_loop0_loop0 I ⟨0#usize, xs.len⟩ xs j x ⦃ G ⦄ := by
    unfold wedge.denominators_loop0_loop0
    refine index_loop _ (fun _ y => G y) _ _ _ _ (by simp) gx ?_ ?_
    · intro i it it' y hi e gy
      have hi : i.val < xs.val.length := by simpa using hi
      simp only [wedge.denominators_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      split
      · step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        refine spec_bind (h.gap a b (hx _ (ha ▸ List.getElem_mem _)) (hx _ (hb ▸ List.getElem_mem _))) fun c hc => ?_
        exact spec_bind (h.product y c gy hc) fun d hd => (spec_ok _).2 ⟨d, rfl, hd⟩
      · exact (spec_ok _).2 ⟨y, rfl, gy⟩
    · intro it it' y e gy
      simpa [wedge.denominators_loop0_loop0.body, e] using gy
  unfold wedge.denominators
  refine spec_bind h.unit fun u hu => ?_
  refine spec_bind (Pₘ := fun r => G r.1 ∧ r.2.1.length = xs.length ∧ r.2.2.length = xs.length ∧ (∀ x ∈ r.2.1.val, G x) ∧ ∀ x ∈ r.2.2.val, G x) ?_ ?_
  · unfold wedge.denominators_loop0
    refine index_loop _ (fun j (r : S × alloc.vec.Vec S × alloc.vec.Vec S) => G r.1 ∧ r.2.1.length = j ∧ r.2.2.length = j ∧
      (∀ x ∈ r.2.1.val, G x) ∧ ∀ x ∈ r.2.2.val, G x) _ _ _ _ (by simp) ⟨hu, rfl, rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨a, b, c⟩ hi e ⟨h1, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h3 h4 h5
      have hi : i.val < xs.val.length := by simpa using hi
      simp only [wedge.denominators_loop0.body, e, bind_tc_ok]
      refine spec_bind h.unit fun v hv => spec_bind (inner i hi v hv) fun x gx => ?_
      step as ⟨c', hc⟩
      step as ⟨b', hb⟩
      refine spec_bind (h.product a x h1 gx) fun d hd => (spec_ok _).2 ⟨_, rfl, hd, by simp [hb]; exact h2, by simp [hc]; exact h3, ?_, ?_⟩
      · simpa [hb, or_imp, forall_and, gx] using h4
      · simpa [hc, or_imp, forall_and, h1] using h5
    · rintro it it' ⟨a, b, c⟩ e hh
      simp only [wedge.denominators_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hh⟩
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [uncurry_apply_pair]
    refine spec_bind (h.inverse a h1) fun v hv => ?_
    rw [rev_eq, bind_tc_ok]
    unfold wedge.denominators_loop1
    refine Nm.falling_loop _ (fun _ (r : S × alloc.vec.Vec S) => G r.1 ∧ r.2.length = xs.length ∧ ∀ x ∈ r.2.val, G x) _ _ _ _ (by simp) ⟨hv, h3, h5⟩ ?_ ?_
    · rintro i it it' ⟨x, o⟩ - hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hi : i.val < xs.val.length := by simpa using hi
      simp only [wedge.denominators_loop1.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      refine spec_bind (h.product t x (g3 _ (ht ▸ List.getElem_mem _)) g1) fun t1 gt => ?_
      step as ⟨_, put, _, hp⟩
      step as ⟨t2, ht2⟩
      refine spec_bind (h.product x t2 g1 (h4 _ (ht2 ▸ List.getElem_mem _))) fun y gy => (spec_ok _).2 ⟨_, rfl, gy, by simp [hp]; exact g2, ?_⟩
      simp only [hp, alloc.vec.Vec.set_val_eq]; exact all_set g3 gt _
    · rintro it it' ⟨x, o⟩ e ⟨-, g⟩
      simp only [wedge.denominators_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem weights_ok (w : wedge.Wedge C S R U) (x : S) (gx : G x) (h1 : ∀ y ∈ w.points.val, G y) (h2 : ∀ y ∈ w.below.val, G y)
    (h3 : w.below.length = w.points.length) : wedge.Wedge.weights I w x ⦃ r => r.length = w.points.length ∧ ∀ y ∈ r.val, G y ⦄ := by
  unfold wedge.Wedge.weights
  have cl : alloc.vec.CloneVec.clone I.PublicInst.coremarkerCopyInst.cloneInst w.below = ok w.below := by
    obtain ⟨s, e, q⟩ := spec_imp_exists (Slice.clone_spec (s := w.below.slice) fun x _ => h.clone x)
    simp [alloc.vec.CloneVec.clone, e, ← q]
  simp only [cl, bind_tc_ok]
  refine spec_bind h.unit fun u hu => spec_bind (Pₘ := fun r => r.length = w.points.length ∧ ∀ y ∈ r.val, G y) ?_ fun o ⟨o1, o2⟩ => ?_
  · unfold wedge.Wedge.weights_loop0
    refine index_loop _ (fun _ (r : alloc.vec.Vec S × S) => G r.2 ∧ r.1.length = w.points.length ∧ ∀ x ∈ r.1.val, G x) _ _ _ _ (by simp) ⟨hu, h3, h2⟩ ?_ ?_
    · rintro i it it' ⟨o, r⟩ hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hi : i.val < w.points.val.length := by simpa using hi
      simp only [wedge.Wedge.weights_loop0.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      refine spec_bind (h.product t r (g3 _ (ht ▸ List.getElem_mem _)) g1) fun t1 gt => ?_
      step as ⟨_, put, _, hp⟩
      step as ⟨t2, ht2⟩
      refine spec_bind (h.gap x t2 gx (h1 _ (ht2 ▸ List.getElem_mem _))) fun t3 g => spec_bind (h.product r t3 g1 g) fun y gy =>
        (spec_ok _).2 ⟨_, rfl, gy, by simp [hp]; exact g2, ?_⟩
      simp only [hp, alloc.vec.Vec.set_val_eq]; exact all_set g3 gt _
    · rintro it it' ⟨o, r⟩ e ⟨-, g⟩
      simp only [wedge.Wedge.weights_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · refine spec_bind h.unit fun v hv => ?_
    rw [rev_eq, bind_tc_ok]
    unfold wedge.Wedge.weights_loop1
    refine Nm.falling_loop _ (fun _ (r : alloc.vec.Vec S × S) => G r.2 ∧ r.1.length = w.points.length ∧ ∀ x ∈ r.1.val, G x) _ _ _ _ (by simp) ⟨hv, o1, o2⟩ ?_ ?_
    · rintro i it it' ⟨o, r⟩ - hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hi : i.val < w.points.val.length := by simpa using hi
      simp only [wedge.Wedge.weights_loop1.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      refine spec_bind (h.product t r (g3 _ (ht ▸ List.getElem_mem _)) g1) fun t1 gt => ?_
      step as ⟨_, put, _, hp⟩
      step as ⟨t2, ht2⟩
      refine spec_bind (h.gap x t2 gx (h1 _ (ht2 ▸ List.getElem_mem _))) fun t3 g => spec_bind (h.product r t3 g1 g) fun y gy =>
        (spec_ok _).2 ⟨_, rfl, gy, by simp [hp]; exact g2, ?_⟩
      simp only [hp, alloc.vec.Vec.set_val_eq]; exact all_set g3 gt _
    · rintro it it' ⟨o, r⟩ e ⟨-, g⟩
      simp only [wedge.Wedge.weights_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem columns_ok (hw : Words64) (t d a : Usize) (u : Slice Usize) (sy p b col low) (hu : u.length = 11) (hu' : ∀ x ∈ u.val, x.val < 25)
    (h1 : ∀ y ∈ p.val, G y) (h2 : ∀ y ∈ b.val, G y) (h3 : b.length = p.length) (h4 : col.length = 22 * p.length) (h5 : p.length ≤ 25) :
    wedge.Wedge.new_loop0_loop1 I ⟨0#usize, 11#usize⟩ t d a u 11#usize sy p b col low ⦃ _ => True ⦄ := by
  have m := hw.max
  unfold wedge.Wedge.new_loop0_loop1
  refine index_loop _ (fun _ (r : alloc.vec.Vec S) => r.length = 22 * p.length) _ _ _ _ (by simp) h4 ?_ ?_
  · intro i it it' c hi e hc
    have hi : i.val < 11 := hi
    simp only [wedge.Wedge.new_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    refine spec_bind (h.point q (hu' _ (hq ▸ List.getElem_mem _))) fun x gx => ?_
    refine spec_bind (weights_ok h ⟨t, d, 11#usize, a, sy, p, b, c, low⟩ x gx h1 h2 h3) fun w ⟨w1, w2⟩ => ?_
    dsimp only at w1
    refine spec_bind (Pₘ := fun r => r.length = 22 * p.length) ?_ fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
    unfold wedge.Wedge.new_loop0_loop1_loop0
    refine index_loop _ (fun _ (r : alloc.vec.Vec S) => r.length = 22 * p.length) _ _ _ _ (by simp) hc ?_ ?_
    · intro r it it' c hr e hc
      have hr : r.val < w.val.length := by simpa using hr
      simp only [wedge.Wedge.new_loop0_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      refine spec_bind (h.neg y (w2 _ (hy ▸ List.getElem_mem _))) fun z _ => ?_
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨_, put, _, hp⟩
      step as ⟨y', _⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      have : (put z).length = c.length := by simp [hp]
      step as ⟨_, put', _, hp'⟩
      exact ⟨_, rfl, by simp [hp', hp]; exact hc⟩
    · intro it it' c e hc
      simpa [wedge.Wedge.new_loop0_loop1_loop0.body, e] using hc
  · intro it it' c e hc
    simp [wedge.Wedge.new_loop0_loop1.body, e]

omit h in
/-- The shape of a run of size a of the dealer d. -/
def IsWedge (w : wedge.Wedge C S R U) (d a : ℕ) : Prop := w.s = 11#usize ∧ w.a.val = a ∧ w.symbols.length = 25 ∧
  ∀ i < 11, (w.symbols.val[(d + 1 + i) % 25]!).val = i
theorem wedge_new (hw : Words64) (d a : Usize) (u : Slice Usize) (hd : d.val < 25) (ha : 1 ≤ a.val ∧ a.val ≤ 6)
    (hu : nats u.val = (List.range 11).map fun i => (d.val + 1 + i) % 25) :
    wedge.Wedge.new I 25#usize d 12#usize a u ⦃ (IsWedge · d.val a.val) ⦄ := by
  have m := hw.max
  have lu : u.val.length = 11 := by simpa using congrArg List.length hu
  have len : u.len = 11#usize := UScalar.eq_of_val_eq (by simpa using lu)
  have vu (i) (hi : i < u.val.length) : (u.val[i]).val = (d.val + 1 + i) % 25 := by
    have := congrArg (·[i]?) hu
    simpa [nats, hi, lu ▸ hi] using this
  have hu' : ∀ x ∈ u.val, x.val < 25 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [vu i hi]; omega
  unfold wedge.Wedge.new
  simp only [len]
  step
  step
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step
  step
  step as ⟨i2, hi2⟩
  step
  refine spec_bind (alloc.vec.from_elem_spec _ _ 25#usize rfl) fun sy ⟨e, ls⟩ => ?_
  step as ⟨i3, _⟩
  refine spec_bind (Pₘ := fun r => r.1.length = 25 ∧ ∀ i < 11, (r.1.val[(d.val + 1 + i) % 25]!).val = i) ?_ ?_
  swap
  · rintro ⟨v, v1, v2, v3, t1⟩ hh
    exact (spec_ok _).2 ⟨rfl, rfl, hh⟩
  unfold wedge.Wedge.new_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.length = 25 ∧ ∀ j < 25, (r.val[(d.val + 1 + j) % 25]!).val = if j < k then j else 25) _ _ _ _
    (by simp) ⟨ls, fun j hj => by rw [e, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl⟩ ?_ ?_
  · intro i it it' r hi e ⟨r1, r2⟩
    have hi : i.val < 11 := hi
    simp only [wedge.Wedge.new_loop0.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    have vq : q.val = (d.val + 1 + i.val) % 25 := hq ▸ vu _ _
    have ne : q ≠ d := fun c => by rw [c] at vq; omega
    step
    step as ⟨q', hq'⟩
    have : q' = q := hq'.trans hq.symm
    subst this
    step as ⟨y, hy⟩
    have : y = 25#usize := UScalar.eq_of_val_eq (by rw [hy, Nm.bang_eq, vq, r2 _ (by omega), if_neg (by omega)]; rfl)
    step
    step as ⟨q'', hq''⟩
    have : q'' = q' := hq''.trans hq.symm
    subst this
    step as ⟨_, put, _, hp⟩
    refine ⟨_, rfl, by simp [hp]; exact r1, fun j hj => ?_⟩
    rw [hp, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac), vq]
    split_ifs with c1 c2 c3
    · omega
    · omega
    · rw [r2 j hj, if_pos (by omega)]
    · rw [r2 j hj, if_neg (by omega)]
  · intro it it' r e ⟨r1, r2⟩
    simp only [wedge.Wedge.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x => (x.1.length = 25 ∧ ∀ i < 11, (x.1.val[(d.val + 1 + i) % 25]!).val = i) ∧ x.2.length ≤ 25 ∧ ∀ y ∈ x.2.val, G y) ?_ ?_
    · unfold wedge.Wedge.new_loop0_loop0
      refine index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec S) => (x.1.length = 25 ∧ ∀ i < 11, (x.1.val[(d.val + 1 + i) % 25]!).val = i) ∧
        x.2.length ≤ k ∧ ∀ y ∈ x.2.val, G y) _ _ _ _ (by simp) ⟨⟨r1, fun j hj => by rw [r2 j (by omega), if_pos (by exact hj)]⟩, by simp, by simp⟩ ?_ ?_
      · rintro q it it' ⟨s, p⟩ hq e ⟨⟨s1, s2⟩, p1, p2⟩
        dsimp only at s1 s2 p1 p2
        have hq : q.val < 25 := hq
        simp only [wedge.Wedge.new_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        split
        · step as ⟨y, hy⟩
          split
          · rename_i c
            step as ⟨z, hz⟩
            step as ⟨_, put, _, hp⟩
            refine spec_bind (h.point q hq) fun x gx => ?_
            step as ⟨p', hp'⟩
            refine ⟨_, rfl, by simp [hp]; exact s1, fun j hj => ?_, by simp [hp']; exact p1, by simpa [hp', or_imp, forall_and, gx] using p2⟩
            simp only [hp, alloc.vec.Vec.set_val_eq]
            rw [Nm.bang_set _ _ _ _ (by scalar_tac), if_neg, s2 j hj]
            intro c'
            have := s2 j hj
            rw [c', ← Nm.bang_eq _ _ (by scalar_tac), ← hy, c] at this
            have : 25 = j := this
            omega
          · exact (spec_ok _).2 ⟨_, rfl, s1, s2, by dsimp only; omega, p2⟩
        · exact (spec_ok _).2 ⟨_, rfl, ⟨s1, s2⟩, by dsimp only; omega, p2⟩
      · rintro it it' ⟨s, p⟩ e hh
        simp only [wedge.Wedge.new_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hh⟩
    · rintro ⟨s, p⟩ ⟨s1, p1, p2⟩
      dsimp only at s1 p1 p2
      simp only [uncurry_apply_pair]
      refine spec_bind (denominators_ok h _ (by simpa using p2) (by simpa using p1)) fun b ⟨b1, b2⟩ => ?_
      step as ⟨k, hk⟩
      step as ⟨k1, hk1⟩
      rw [show k = 24#usize from UScalar.eq_of_val_eq (by scalar_tac)]
      step with table_returns hw k1 (by omega) as ⟨low⟩
      step as ⟨n, hn⟩
      step as ⟨n', hn'⟩
      refine spec_bind h.origin fun o _ => spec_bind (alloc.vec.from_elem_spec _ o n' (h.clone o)) fun col ⟨_, lc⟩ => ?_
      refine spec_bind (columns_ok h hw _ d a u s p b col low lu hu' p2 b2 (by simpa using b1) (by scalar_tac) p1) fun v _ => ?_
      exact (spec_ok _).2 ⟨_, rfl, s1⟩

omit h
/-- What member i reads in one run of size k. -/
def readsOf (k i : ℕ) : List (ℕ × ℕ × Bool) := (coordinates (k - 1)).zipIdx.filterMap fun J => if J.1.testBit i then none else
  some (J.2, (coordinates k).idxOf (J.1 ||| 2 ^ i), decide (size (J.1 % 2 ^ i) % 2 = 1))
def trip (x : Usize × Usize × Bool) : ℕ × ℕ × Bool := (x.1.val, x.2.1.val, x.2.2)
variable {w : wedge.Wedge C S R U} {d a : ℕ} (hw : IsWedge w d a) (ha : 1 ≤ a ∧ a ≤ 6)
include hw ha
theorem wedge_sharings : wedge.Wedge.sharings I w ⦃ r => r.val = Nat.choose 11 (a - 1) ⦄ := by
  obtain ⟨e1, e2, -⟩ := hw
  unfold wedge.Wedge.sharings
  step as ⟨i, hi⟩
  rw [e1]
  step with choose_is 11#usize i (by simp) (by omega) as ⟨r, hr⟩
  rw [hr, hi, e2]
theorem wedge_listed : wedge.Wedge.listed I w ⦃ r => r.val = Nat.choose 11 a ⦄ := by
  obtain ⟨e1, e2, -⟩ := hw
  unfold wedge.Wedge.listed
  rw [e1, ← e2]
  exact choose_is 11#usize w.a (by simp) (by omega)
theorem wedge_reads (h64 : Words64) (q : Usize) (i : ℕ) (hi : i < 11) (hq : q.val = (d + 1 + i) % 25) :
    wedge.Wedge.reads I w q ⦃ r => r.val.map trip = readsOf a i ⦄ := by
  have m := h64.max
  have nb : UScalarTy.U32.numBits = 32 := rfl
  have hw' := hw
  obtain ⟨e1, e2, e3, e4⟩ := hw'
  unfold wedge.Wedge.reads
  step as ⟨x, hx⟩
  have vx : x.val = i := by rw [hx, Nm.bang_eq, hq, e4 i hi]
  step as ⟨k, hk⟩
  step with one_shl k (by omega) as ⟨p, hp⟩
  have : 0 < 2 ^ k.val := by positivity
  step as ⟨s, hs⟩
  rw [if_pos (show x < w.s by rw [e1]; scalar_tac)]
  step with wedge_sharings (I := I) hw ha as ⟨n, hn⟩
  have len := coordinates_length (k := a - 1) (by omega)
  have co (j) (hj : j < (coordinates (a - 1)).length) : (coordinates (a - 1))[j] = nx^[j] s.val := by
    simp only [← walks (a - 1) (by omega), walk_eq, List.getElem_map, List.getElem_range]
    rw [hs, hp, hk, e2]
  have bd : Nat.choose 11 (a - 1) ≤ 2 ^ 11 := Nat.choose_le_two_pow _ _
  unfold wedge.Wedge.reads_loop readsOf
  generalize hf : (fun J : ℕ × ℕ => if J.1.testBit i then none else
    some (J.2, (coordinates a).idxOf (J.1 ||| 2 ^ i), decide (size (J.1 % 2 ^ i) % 2 = 1))) = f
  refine index_loop _ (fun j (r : alloc.vec.Vec (Usize × Usize × Bool) × U32) => r.2.val = nx^[j] s.val ∧ r.1.length ≤ j ∧
    r.1.val.map trip = ((coordinates (a - 1)).zipIdx.take j).filterMap f) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨o, z⟩ hj e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have hj' : j.val < (coordinates (a - 1)).length := by omega
    have vz : (coordinates (a - 1))[j.val] = z.val := (co _ hj').trans g1.symm
    obtain ⟨z1, z2⟩ := mem_coordinates.1 (vz ▸ List.getElem_mem hj')
    have tk : ((coordinates (a - 1)).zipIdx.take (j.val + 1)).filterMap f = o.val.map trip ++ (f (z.val, j.val)).toList := by
      rw [List.take_succ_eq_append_getElem (by simpa using hj'), List.filterMap_append, ← g3, List.getElem_zipIdx, vz, Nat.zero_add,
        List.filterMap_cons]
      cases f (z.val, j.val) <;> rfl
    simp only [wedge.Wedge.reads_loop.body, e, bind_tc_ok, lift]
    step as ⟨t, ht⟩
    rw [vx] at ht
    refine spec_bind (Pₘ := fun r => r.length ≤ j.val + 1 ∧ r.val.map trip = o.val.map trip ++ (f (z.val, j.val)).toList) ?_ fun o' ⟨o1, o2⟩ => ?_
    · split
      · rename_i c
        have c := (bit_zero z t i ht).1 c
        step with one_shl x (by omega) as ⟨b, hb⟩
        rw [vx] at hb
        have pw : 2 ^ i < 2 ^ 11 := Nat.pow_lt_pow_right (by norm_num) hi
        have vo : (z ||| b).val = z.val ||| 2 ^ i := by rw [UScalar.val_or, hb]
        have lt := Nat.or_lt_two_pow z1 pw
        step with rank_is h64 (z ||| b) (by omega) as ⟨y, hy, _⟩
        rw [vo, rank_idx (k := a) (by omega) (mem_coordinates.2 ⟨lt, by rw [size_or (by omega) c, z2]; omega⟩)] at hy
        have od : wedge.odd_below z x ⦃ r => r = decide (size (z.val % 2 ^ i) % 2 = 1) ⦄ := by
          unfold wedge.odd_below
          step with one_shl x (by omega) as ⟨b, hb⟩
          have : 0 < 2 ^ x.val := by positivity
          step as ⟨b', hb'⟩
          simp only [lift, bind_tc_ok]
          step with ones_is (z &&& b') as ⟨c, hc, _⟩
          step as ⟨r, hr⟩
          rw [Scalar.and_low (k := i) (by rw [hb', hb, vx])] at hc
          rw [← hc, ← hr]
          exact decide_eq_decide.2 ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
        step with od as ⟨u, hu⟩
        step as ⟨o', ho⟩
        refine ⟨by simp [ho]; exact g2, ?_⟩
        rw [ho, List.map_append, ← hf]
        simp [c, trip, hy, hu]
      · rename_i c
        have c : z.val.testBit i = true := by simpa using mt (bit_zero z t i ht).2 c
        exact (spec_ok _).2 ⟨by omega, by rw [← hf]; simp [c]⟩
    · step with next_is z (by omega) as ⟨z', hz⟩
      exact ⟨_, rfl, by rw [Function.iterate_succ_apply', ← g1]; exact hz, o1, o2.trans tk.symm⟩
  · rintro it it' ⟨o, z⟩ e ⟨-, -, g⟩
    simp only [wedge.Wedge.reads_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [g, List.take_of_length_le (by simp; omega)]

end Refine.PingoHelped.Dealt
