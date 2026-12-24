-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Skip
import Refine.FlatRegistered.Proof.Same.Lanes
import Refine.Flat.Proof.Held
/-! # The closed forms of the zerocheck -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)
open Refine.Flat.Forms (up gW woW lowW)

/-- The constants are those of the crate. -/
def Fixed (B : Bool8 K L) : Prop := Forms.Words B ∧ B.Y = twist
theorem fixed_constants (S : Aggregate.Flat.Digested) : Fixed (constants S twist) := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
/-- The draws with their tables. -/
structure DrawnIs (B : Bool8 K L) (d : boolean.forms.Drawn) (D : Drawn L) : Prop where
  fixed : Fixed B
  lag : Pt IsL d.lag.val 64 D.lag
  al : Pt IsL d.al.val 6 D.al
  rt : Pt IsL d.rt.val 256 (eqv 8 D.rt)
  zt : Pt IsL d.zt.val 256 (eqv 8 D.zt)
  zy : Pt IsL d.zy.val 32 (eqv 5 D.zy)
  wb1 : Pt IsL d.wb1.val 25 (B.wb1 D)

variable {B : Bool8 K L} {D : Drawn L} {z : L} {a : Array e.E 7#usize} {p t : ℕ → L} {d : boolean.forms.Drawn}

theorem R0_eq (hB : Fixed B) : algebraMap K L (toK boolean.fixed.R0) = B.r0 := R0_is.up.trans hB.1.r0.symm
theorem word_weight_spec (hB : Fixed B) (ps : Slice e.E) (h : Pt IsL ps.val 6 p) : boolean.forms.word_weight ps ⦃ r =>
    toL r = ∏ k ∈ range 6, (1 + p k * (1 + algebraMap K L B.x ^ 2 ^ k)) ⦄ := by
  have all : ∀ k : ℕ, k < 6 → ((1 : ℤ) <<< k).bmod (2 ^ 32) = (2 ^ k : ℕ) ∧ 2 ^ k < 64 := by decide
  unfold boolean.forms.word_weight boolean.forms.word_weight_loop
  step as ⟨one, h1⟩
  refine range_loop _ 6 (fun i x => toL x = ∏ k ∈ range i, (1 + p k * (1 + algebraMap K L B.x ^ 2 ^ k))) _ _ _
    (by simpa using h.1) (by simp) (by simp [h1]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [boolean.forms.word_weight_loop.body, e, bind_tc_ok]
    obtain ⟨e1, e2⟩ := all _ hi
    step with h.at i hi as ⟨u, hu⟩
    step with I32.ShiftLeft_spec 1#i32 i (by omega) as ⟨j, hj, _⟩
    have hj : j.val = (2 ^ i.val : ℕ) := by rw [hj, ← e1]; simp [I32.size, I32.numBits]
    step with U64.ShiftLeft_IScalar_spec 1#u64 j (hj ▸ Int.natCast_nonneg _) (hj ▸ by exact_mod_cast e2) as ⟨c, hc, _⟩
    have hc : c.val = 2 ^ 2 ^ i.val := by
      rw [hc, size64, Nat.one_shiftLeft, hj, Int.toNat_natCast]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) e2)
    simp only [lift, bind_tc_ok]
    step with E_mul_k_spec as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, hx, hw, hv, hu, toK_xor, toK_one, toK, hc, Forms.word_pow e2, map_add, map_one, map_pow, hB.1.x, prod_range_succ]
  · intro it x e hx
    simp only [boolean.forms.word_weight_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
theorem in_use_spec {n : ℕ} (x : Slice e.E) (s : Usize) (h : Pt IsL x.val n p) (hn : n ≤ 31) (hs : s.val ≤ 2 ^ n) :
    boolean.forms.in_use x s ⦃ r => toL r = ∑ j ∈ range s.val, eqv n p j ⦄ := by
  have hl : x.len.val = n := by simpa using h.1
  have hb : n < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold boolean.forms.in_use boolean.forms.in_use_loop
  step with Usize.ShiftRight_spec s x.len (by omega) as ⟨q, hq, _⟩
  rw [hl, Nat.shiftRight_eq_div_pow] at hq
  split
  · have : s.val = 2 ^ n := by
      refine le_antisymm hs (not_lt.1 fun c => ?_)
      rw [Nat.div_eq_of_lt c] at hq
      simp_all [UScalar.eq_equiv]
    step as ⟨r, hr⟩
    rw [hr, this, Forms.sum_all]
  · have : s.val < 2 ^ n := by
      have : q.val = 0 := by simp_all [UScalar.eq_equiv]
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 (hq ▸ this)
    refine range_loop _ n (fun i y => toL y = ∑ j ∈ range (s.val % 2 ^ i), eqv i p j) _ _ _ hl (by simp)
      (by simp [toL_ZERO, Nat.mod_one]) ?_ ?_
    · intro i it it' y hi e hy
      simp only [boolean.forms.in_use_loop.body, e, bind_tc_ok]
      step with h.at i hi as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step with Usize.ShiftRight_spec s i (by omega) as ⟨c, hc, _⟩
      simp only [lift, bind_tc_ok]
      have hb : c &&& 1#usize = 1#usize ↔ s.val.testBit i.val = true := by
        rw [← Math.Field.shift_and_one, UScalar.eq_equiv, UScalar.val_and, hc]; rfl
      split
      · step with h.at i hi as ⟨u', hu'⟩
        step as ⟨w, hw⟩
        step as ⟨r, hr⟩
        exact ⟨r, rfl, by rw [hr, hw, hv, hu, hu', hy, Forms.below_step, if_pos (hb.1 ‹_›)]⟩
      · step as ⟨r, hr⟩
        exact ⟨r, rfl, by rw [hr, hv, hu, hy, Forms.below_step, if_neg fun c => ‹¬ _› (hb.2 c)]⟩
    · intro it y e hy
      simp only [boolean.forms.in_use_loop.body, e, bind_tc_ok]
      exact ⟨y, rfl, by rwa [Nat.mod_eq_of_lt this] at hy⟩
theorem subset_spec (x : Slice e.E) (m : U64) (h : Pt IsL x.val 64 t) :
    boolean.forms.subset x m ⦃ r => toL r = ∑ b ∈ range 64, if m.val.testBit b then t b else 0 ⦄ := by
  unfold boolean.forms.subset boolean.forms.subset_loop
  refine range_loop _ 64 (fun i y => toL y = ∑ b ∈ range i, if m.val.testBit b then t b else 0) _ _ _ rfl (by simp)
    (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' y hi e hy
    simp only [boolean.forms.subset_loop.body, e, bind_tc_ok]
    step with U64.ShiftRight_spec m i hi as ⟨c, hc, _⟩
    simp only [lift, bind_tc_ok]
    have hb : c &&& 1#u64 = 1#u64 ↔ m.val.testBit i.val = true := by
      rw [← Math.Field.shift_and_one, UScalar.eq_equiv, UScalar.val_and, hc]; rfl
    split
    · step with h.at i hi as ⟨u, hu⟩
      step with plus_spec as ⟨r, hr⟩
      exact ⟨r, rfl, by rw [hr, hu, hy, sum_range_succ, if_pos (hb.1 ‹_›)]⟩
    · exact ⟨y, rfl, by rw [hy, sum_range_succ, if_neg fun c => ‹¬ _› (hb.2 c), add_zero]⟩
  · intro it y e hy
    simp only [boolean.forms.subset_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
theorem zk_at_spec (hB : Fixed B) (lanes : Slice e.E) (h : Pt IsL lanes.val 32 t) :
    boolean.forms.zk_at lanes ⦃ r => toL r = ∑ y ∈ range 32, t y * B.zk y ⦄ := by
  unfold boolean.forms.zk_at
  simp only [lift, bind_tc_ok]
  step with dot_k_spec lanes _ h (by rw [to_slice_val]; exact ZK_LOW_is) (by norm_num) as ⟨u, hu⟩
  step with h.from 16#usize (by simp) as ⟨s, hs⟩
  step with zk_high_spec hB.1 hB.2 s hs as ⟨v, hv⟩
  step as ⟨r, hr⟩
  rw [hr, hu, hv, show 32 = 5 + 11 + 16 from rfl, sum_range_add, sum_range_add, sum_eq_zero (s := range 11) fun y hy => by
    rw [Forms.zk_mid (by omega) (by have := mem_range.1 hy; omega), mul_zero], add_zero]
  exact congrArg₂ _ (sum_congr rfl fun y hy => by rw [hB.1.low (mem_range.1 hy)]) rfl
theorem skip_value_spec (hB : Fixed B) (g : alloc.vec.Vec e.E) (hg : Pt IsL g.val 63 t) (ha : AtIs a z) :
    boolean.forms.skip_value g a ⦃ r => toL r = B.skip (fun i => t i) z ⦄ := skip_value_of hB.1 g hg ha
theorem lagrange_spec (hB : Fixed B) (ha : AtIs a z) : boolean.forms.lagrange a ⦃ r => Pt IsL r.val 64 (B.lag z) ⦄ :=
  lagrange_of hB.1 ha
theorem drawn_new_spec (hB : Fixed B) (lag al : alloc.vec.Vec e.E) (rt zt : Slice e.E) (zy : alloc.vec.Vec e.E)
    (h1 : Pt IsL lag.val 64 D.lag) (h2 : Pt IsL al.val 6 D.al) (h3 : Pt IsL rt.val 8 D.rt) (h4 : Pt IsL zt.val 8 D.zt)
    (h5 : Pt IsL zy.val 32 (eqv 5 D.zy)) : boolean.forms.Drawn.new lag al rt zt zy ⦃ r => DrawnIs B r D ⦄ := by
  unfold boolean.forms.Drawn.new
  step with lane_weights_spec hB.1 _ _ h2.deref h5.deref as ⟨w, hw⟩
  step with eq_table_spec rt h3 (by norm_num) as ⟨u, hu⟩
  step with eq_table_spec zt h4 (by norm_num) as ⟨v, hv⟩
  exact ⟨hB, h1, h2, hu, hv, h5, hw⟩

theorem rr_spec (h : DrawnIs B d D) (column : Slice e.E) (hc : Pt IsL column.val 19 p) :
    d.rr column ⦃ r => toL r = B.rr D p ⦄ := by
  have c1 := ROUNDS_val
  have c2 := UNITS_val
  have c3 := LOG_WORDS_val
  have c4 := LOG_ROW_SLOTS_val
  unfold boolean.forms.Drawn.rr
  step with hc.upTo _ (c4.trans_le (by norm_num)) as ⟨s, hs⟩
  rw [c4] at hs
  step with eq_table_spec s hs (by norm_num) as ⟨steps, e1⟩
  step with hc.between boolean.fixed.LOG_ROW_SLOTS boolean.fixed.LOG_WORDS (by omega) (by omega) as ⟨s1, hs1⟩
  rw [c3, c4] at hs1
  step with eq_table_spec s1 hs1 (by norm_num) as ⟨lanes, e2⟩
  step with hc.from _ (c3.trans_le (by norm_num)) as ⟨s2, hs2⟩
  rw [c3] at hs2
  step with correlate_spec s2 _ hs2 h.lag.deref as ⟨r, hr⟩
  step with by_side_spec h.fixed.1 _ _ _ h.wb1.deref hr.deref e2.deref as ⟨s0, s11, g0, g1⟩
  step as ⟨i, hi⟩
  rw [c1, c2] at hi
  step with h.rt.vec_upTo i (by omega) as ⟨s7, h7⟩
  step as ⟨j, hj⟩
  rw [c1, c2] at hj
  step with e1.vec_upTo j (by omega) as ⟨s8, h8⟩
  step with dot_spec s7 s8 h7 h8 as ⟨same, hsame⟩
  simp only [lift, bind_tc_ok]
  step with dot_k_spec _ _ e2.deref (by rw [to_slice_val]; exact WO_is) (by norm_num) as ⟨a1, f1⟩
  step with hr.vec_at 0#usize (by simp) as ⟨a2, f2⟩
  step as ⟨a3, f3⟩
  step as ⟨out, f4⟩
  step with h.al.vec_at 4#usize (by simp) as ⟨a4, f5⟩
  step with shifted_spec _ _ h.rt.deref e1.deref as ⟨a5, f6⟩
  step as ⟨a6, f7⟩
  step as ⟨a7, f8⟩
  step as ⟨a8, f9⟩
  step with shifted_spec _ _ h.zt.deref e1.deref as ⟨a9, f10⟩
  step as ⟨a10, f11⟩
  step as ⟨res, f12⟩
  rw [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hsame, g0, g1, hi, hj, min_self, Forms.sum_blocks,
    sum_congr rfl fun l hl => congrArg _ (h.fixed.1.wo (mem_range.1 hl)).symm]
  rfl
theorem kr_spec (h : DrawnIs B d D) : d.kr ⦃ r => toL r = B.kr D ⦄ := by
  let f (j : ℕ) := (∑ u ∈ range 10, eqv 8 D.rt (24 * u + j)) *
    ∑ b ∈ range 64, if (Aggregate.Circuit.Rounds.Zerocheck.RC.getD j 0).getLsbD b then D.lag b else 0
  unfold boolean.forms.Drawn.kr boolean.forms.Drawn.kr_loop
  refine WP.spec_bind (range_loop _ 24 (fun i x => toL x = ∑ j ∈ range i, f j)
    (fun y : boolean.forms.Drawn × e.E => y.1 = d ∧ toL y.2 = ∑ j ∈ range 24, f j) _ _ ROUNDS_val (by simp)
    (by simp [toL_ZERO]) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [boolean.forms.Drawn.kr_loop.body, e, bind_tc_ok]
    step with over_units_spec _ i h.rt.deref hi as ⟨u, hu⟩
    step with RC_is.array_at i hi as ⟨c, hc⟩
    step with subset_spec _ c h.lag.deref as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step with plus_spec as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, hx, hw, hu, hv, hc, sum_range_succ f]; rfl⟩
  · intro it x e hx
    simp only [boolean.forms.Drawn.kr_loop.body, e, bind_tc_ok]
    exact ⟨(d, x), rfl, rfl, hx⟩
  · rintro ⟨_, s⟩ ⟨rfl, hs⟩
    step with h.al.vec_at 4#usize (by simp) as ⟨u, hu⟩
    step with WO_is.array_at 0#usize (by simp) as ⟨c, hc⟩
    step with E_mul_k_spec as ⟨v, hv⟩
    step as ⟨r, hr⟩
    rw [hr, hu, hv, hs, hc.up, Bool8.kr, sum_comm, h.fixed.1.wo (by norm_num), mul_assoc, mul_comm (up _)]
    simp only [f, sum_mul]
theorem generic_spec (h : DrawnIs B d D) (index : Slice e.E) (hi : Pt IsL index.val 13 p) : d.generic index ⦃ r => toL r =
    D.al 4 * (eqv 3 p 2 + B.g 1 * eqv 3 p 5) * (∑ y ∈ range 16, eqv 4 (drop 3 p) y * B.zk (16 + y)) *
      (∑ t ∈ range 64, eqv 6 (drop 7 p) t * eqv 8 D.rt t) +
    (D.al 0 * eqv 3 p 0 + D.al 1 * eqv 3 p 1 + B.g 1 * D.al 2 * eqv 3 p 3 + D.al 3 * eqv 3 p 4) *
      (∑ y ∈ range 16, eqv 4 (drop 3 p) y * eqv 5 D.zy (16 + y)) * ∑ t ∈ range 64, eqv 6 (drop 7 p) t * eqv 8 D.zt t ⦄ := by
  have hA := ALPHA_is.up.trans (h.fixed.1.g (k := 1) (by norm_num)).symm
  unfold boolean.forms.Drawn.generic
  step with hi.upTo 3#usize (by simp) as ⟨s, hs⟩
  step with eq_table_spec s hs (by simp) as ⟨sel, e1⟩
  step with hi.between 3#usize 7#usize (by simp) (by simp) as ⟨s1, hs1⟩
  step with eq_table_spec s1 hs1 (by simp) as ⟨yb, e2⟩
  step with hi.from 7#usize (by simp) as ⟨s2, hs2⟩
  step with eq_table_spec s2 hs2 (by simp) as ⟨slot, e3⟩
  replace e1 : Pt IsL sel.val 8 (eqv 3 p) := e1
  replace e2 : Pt IsL yb.val 16 (eqv 4 (drop 3 p)) := e2
  replace e3 : Pt IsL slot.val 64 (eqv 6 (drop 7 p)) := e3
  step with h.al.vec_at 4#usize (by simp) as ⟨a1, f1⟩
  step with e1.vec_at 2#usize (by simp) as ⟨a2, f2⟩
  step with e1.vec_at 5#usize (by simp) as ⟨a3, f3⟩
  step with E_mul_k_spec as ⟨a4, f4⟩
  step as ⟨a5, f5⟩
  step as ⟨w0, g0⟩
  step with h.al.vec_at 0#usize (by simp) as ⟨a6, f6⟩
  step with e1.vec_at 0#usize (by simp) as ⟨a7, f7⟩
  step as ⟨a8, f8⟩
  step with h.al.vec_at 1#usize (by simp) as ⟨a9, f9⟩
  step with e1.vec_at 1#usize (by simp) as ⟨a10, f10⟩
  step as ⟨a11, f11⟩
  step as ⟨a12, f12⟩
  step with h.al.vec_at 2#usize (by simp) as ⟨a13, f13⟩
  step with E_mul_k_spec as ⟨a14, f14⟩
  step with e1.vec_at 3#usize (by simp) as ⟨a15, f15⟩
  step as ⟨a16, f16⟩
  step as ⟨a17, f17⟩
  step with h.al.vec_at 3#usize (by simp) as ⟨a18, f18⟩
  step with e1.vec_at 4#usize (by simp) as ⟨a19, f19⟩
  step as ⟨a20, f20⟩
  step as ⟨w1, g1⟩
  step with zk_high_spec h.fixed.1 h.fixed.2 _ e2.deref as ⟨y0, k0⟩
  step with h.zy.vec_from 16#usize (by simp) as ⟨s5, h5⟩
  step with dot_spec _ s5 e2.deref h5 as ⟨y1, k1⟩
  step as ⟨a21, f21⟩
  step with h.rt.vec_upTo 64#usize (by simp) as ⟨s7, h7⟩
  step with dot_spec _ s7 e3.deref h7 as ⟨a22, f22⟩
  step as ⟨a23, f23⟩
  step as ⟨a24, f24⟩
  step with h.zt.vec_upTo 64#usize (by simp) as ⟨s9, h9⟩
  step with dot_spec _ s9 e3.deref h9 as ⟨a25, f25⟩
  step as ⟨a26, f26⟩
  step as ⟨r, hr⟩
  rw [hr, f26, f25, f24, f23, f22, f21, k1, k0, g1, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, g0,
    f5, f4, f3, f2, f1, hA, mul_comm (eqv 3 p _) (B.g 1), mul_comm (D.al _) (B.g 1)]
  rfl
theorem wrow_spec (h : DrawnIs B d D) (row : Slice e.E) (hr : Pt IsL row.val 20 p) :
    d.wrow row ⦃ r => toL r = B.wrow D p ⦄ := by
  unfold boolean.forms.Drawn.wrow
  step with hr.at 6#usize (by simp) as ⟨c, hc⟩
  step with hr.from 7#usize (by simp) as ⟨index, hi⟩
  replace hi : Pt IsL index.val 13 (drop 7 p) := hi
  step with hr.upTo 6#usize (by simp) as ⟨s, hs⟩
  step with correlate_spec s _ hs h.lag.deref as ⟨r, e1⟩
  step with hi.upTo 5#usize (by simp) as ⟨s4, h4⟩
  step with eq_table_spec s4 h4 (by simp) as ⟨v, hv⟩
  step with by_side_spec h.fixed.1 _ _ _ h.wb1.deref e1.deref hv.deref as ⟨s0, s1, g0, g1⟩
  step with hi.from 5#usize (by simp) as ⟨s6, h6⟩
  step with first_steps_spec s6 _ _ h6 h.rt.deref h.zt.deref as ⟨b0, b1, k0, k1⟩
  step as ⟨a1, f1⟩
  step with e1.vec_at 0#usize (by simp) as ⟨a2, f2⟩
  step with generic_spec h index hi as ⟨a3, f3⟩
  step as ⟨a4, f4⟩
  step as ⟨a5, f5⟩
  step with h.al.vec_at 4#usize (by simp) as ⟨a6, f6⟩
  step as ⟨a7, f7⟩
  step as ⟨a8, f8⟩
  step as ⟨a9, f9⟩
  step as ⟨a10, f10⟩
  step as ⟨a11, f11⟩
  step as ⟨res, f12⟩
  rw [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hc, g0, g1, k0, k1]
  rfl

end Refine.FlatRegistered.Code
