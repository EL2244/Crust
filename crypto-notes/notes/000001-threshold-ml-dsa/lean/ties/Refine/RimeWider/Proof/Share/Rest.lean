import Refine.RimeWider.Proof.Share.Finish
import Refine.RimeWider.Proof.Share.Means
/-! # The rest, on words -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (get_set slice_index vec_index add64 mul64 exact64)

theorem minus64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : x - y ⦃ z => z.val = x.val - y.val ⦄ := by
  have := abs_lt.1 h
  exact IScalar.sub_spec (by rw [IScalar.min_IScalarTy_I64_eq]; simp [I64.min, I64.numBits]; omega)
    (by rw [IScalar.max_IScalarTy_I64_eq]; simp [I64.max, I64.numBits]; omega)
theorem vec_index_mut (v : alloc.vec.Vec Long) (l : Usize) (h : l.val < v.val.length) :
    v.index_mut_usize l ⦃ a back => a = v.val[l.val]! ∧ ∀ y, (back y).val = v.val.set l.val y ⦄ := by
  step as ⟨a, back, e1, e2⟩
  exact ⟨by rw [e1, getElem!_pos], fun y => by rw [e2]; simp⟩
/-- The last loop on a ramp: the share less the rounded sum. -/
theorem rounding_loop (lcm : I64) (x acc rest : alloc.vec.Vec Long) (n : Usize) (hn : n.val = 11) (hx : x.val.length = 11)
    (ha : acc.val.length = 11) (hr : rest.val.length = 11) (bx : ∀ p < 2816, |co x.val p| ≤ 2 ^ 44)
    (ba : ∀ p < 2816, |lcm.val * co acc.val p| < 2 ^ 62) : share.finish_loop2 ⟨0#usize, n⟩ lcm x acc rest ⦃ y r => y = x ∧
      r.val.length = 11 ∧ ∀ p < 2816, co r.val p = co x.val p - (lcm.val * co acc.val p + 2 ^ 19) / 2 ^ 20 ⦄ := by
  have w20 : params.WEIGHT = 20#u32 := by unfold params.WEIGHT; rfl
  unfold share.finish_loop2
  refine spec_mono (grid_loop (σ := alloc.vec.Vec Long × alloc.vec.Vec Long × alloc.vec.Vec Long) (·.2.2.val)
    (fun s => s.1 = x ∧ s.2.1 = acc) (fun p u => u = co x.val p - (lcm.val * co acc.val p + 2 ^ 19) / 2 ^ 20)
    (fun s => (s.1, s.2.2)) _ n hn (x, acc, rest) ⟨rfl, rfl⟩ hr ?_ ?_) ?_
  · rintro l it it' ⟨x', acc', y⟩ hl e ⟨(q1 : x' = x), (q2 : acc' = acc)⟩ hy -
    subst x' acc'
    simp only [share.finish_loop2.body, e, bind_tc_ok, share.finish_loop2_loop0]
    refine spec_bind (row_loop (σ := alloc.vec.Vec Long × alloc.vec.Vec Long × alloc.vec.Vec Long) (·.2.2.val)
      (fun s => s.1 = x ∧ s.2.1 = acc) (fun p u => u = co x.val p - (lcm.val * co acc.val p + 2 ^ 19) / 2 ^ 20) _ l.val hl
      (x, acc, y) ⟨rfl, rfl⟩ hy ?_ ?_) ?_
    · rintro j it it' ⟨x', acc', z⟩ hj e ⟨(q1 : x' = x), (q2 : acc' = acc)⟩ (hz : z.val.length = 11) -
      subst x' acc'
      have hp : 256 * l.val + j.val < 2816 := by omega
      have b1 := abs_le.1 (bx _ hp)
      have b2 := abs_lt.1 (ba _ hp)
      simp only [share.finish_loop2_loop0.body, e, bind_tc_ok, w20]
      refine spec_bind (vec_index acc l (by omega)) fun a ea => ?_
      step with Refine.Mldsa.read_spec as ⟨i, ei⟩
      have ei : i.val = co acc.val (256 * l.val + j.val) := by rw [co_at _ _ _ hj, ei, ea]
      refine spec_bind (mul_long lcm i (congrArg _ ei) (by rw [abs_lt]; omega)) fun i1 e1 => ?_
      step as ⟨i2, e2⟩
      refine spec_bind (IScalar.ShiftLeft_spec (1#i64) i2 (by simp; omega)) fun i3 ⟨e3, _⟩ => ?_
      have e3 : i3.val = 2 ^ 19 := by rw [e3, e2]; decide
      refine spec_bind (plus64 i1 i3 (by rw [abs_lt, e1, e3]; clear * - b2; omega)) fun i4 e4 => ?_
      refine spec_bind (IScalar.ShiftRight_spec i4 20#u32 (by simp)) fun c ⟨ec, _⟩ => ?_
      have ec : c.val = (lcm.val * co acc.val (256 * l.val + j.val) + 2 ^ 19) / 2 ^ 20 := by rw [ec, shr_eq, e4, e1, e3]; rfl
      refine spec_bind (vec_index x l (by omega)) fun a1 ea1 => ?_
      step with Refine.Mldsa.read_spec as ⟨i5, e5⟩
      have e5 : i5.val = co x.val (256 * l.val + j.val) := by rw [co_at _ _ _ hj, e5, ea1]
      refine spec_bind (minus64 i5 c (by rw [abs_lt, e5, ec]; clear * - b1 b2; omega)) fun u eu => ?_
      refine spec_bind (vec_index_mut z l (by omega)) ?_
      rintro ⟨a2, back⟩ ⟨f1, f2⟩
      step as ⟨a3, f3⟩
      exact ⟨(x, acc, back a3), u, rfl, rfl, rfl, by rw [← f1, ← f3]; exact f2 a3, by rw [eu, e5, ec]⟩
    · rintro it it' ⟨a, b, z⟩ e
      simp [share.finish_loop2_loop0.body, e]
    · rintro ⟨a, b, z⟩ ⟨hJ, hz⟩
      exact (spec_ok _).2 ⟨_, rfl, hJ, hz⟩
  · rintro it it' ⟨a, b, y⟩ e
    simp [share.finish_loop2.body, e]
  · rintro _ ⟨⟨_, _, y⟩, rfl, ⟨rfl, rfl⟩, hy, h⟩
    exact ⟨rfl, hy, h⟩
/-- The last loop with a family of groups: the share less the rounded sum of means. -/
theorem means_loop (fixed : U32) (hf : fixed.val = 24) (x rest : alloc.vec.Vec Long) (acc : alloc.vec.Vec I128) (n : Usize)
    (hn : n.val = 11) (hx : x.val.length = 11) (ha : acc.val.length = 2816) (hr : rest.val.length = 11)
    (bx : ∀ p < 2816, |co x.val p| ≤ 2 ^ 44) (ba : ∀ p < 2816, |wd acc.val p| ≤ 2 ^ 83) :
    share.less_means_loop1 ⟨0#usize, n⟩ fixed x acc rest ⦃ y r => y = x ∧
      r.val.length = 11 ∧ ∀ p < 2816, co r.val p = co x.val p - (wd acc.val p + 2 ^ 23) / 2 ^ 24 ⦄ := by
  have big := @usize_big
  unfold share.less_means_loop1
  refine spec_mono (grid_loop (σ := alloc.vec.Vec Long × alloc.vec.Vec I128 × alloc.vec.Vec Long) (·.2.2.val)
    (fun s => s.1 = x ∧ s.2.1 = acc) (fun p u => u = co x.val p - (wd acc.val p + 2 ^ 23) / 2 ^ 24)
    (fun s => (s.1, s.2.2)) _ n hn (x, acc, rest) ⟨rfl, rfl⟩ hr ?_ ?_) ?_
  · rintro l it it' ⟨x', acc', y⟩ hl e ⟨(q1 : x' = x), (q2 : acc' = acc)⟩ hy -
    subst x' acc'
    simp only [share.less_means_loop1.body, e, bind_tc_ok, share.less_means_loop1_loop0]
    refine spec_bind (row_loop (σ := alloc.vec.Vec Long × alloc.vec.Vec I128 × alloc.vec.Vec Long) (·.2.2.val)
      (fun s => s.1 = x ∧ s.2.1 = acc) (fun p u => u = co x.val p - (wd acc.val p + 2 ^ 23) / 2 ^ 24) _ l.val hl
      (x, acc, y) ⟨rfl, rfl⟩ hy ?_ ?_) ?_
    · rintro j it it' ⟨x', acc', z⟩ hj e ⟨(q1 : x' = x), (q2 : acc' = acc)⟩ (hz : z.val.length = 11) -
      subst x' acc'
      have hp : 256 * l.val + j.val < 2816 := by omega
      have b1 := abs_le.1 (bx _ hp)
      have b2 := abs_le.1 (ba _ hp)
      simp only [share.less_means_loop1_loop0.body, e, bind_tc_ok, lift]
      step as ⟨k, ek⟩
      step as ⟨k1, ek1⟩
      refine spec_bind (vec_index acc k1 (by omega)) fun i ei => ?_
      have ei : i.val = wd acc.val (256 * l.val + j.val) := by rw [ei, ek1, ek, wd]
      step as ⟨i2, e2⟩
      refine spec_bind (IScalar.ShiftLeft_spec (1#i128) i2 (by simp; omega)) fun i3 ⟨e3, _⟩ => ?_
      have e3 : i3.val = 2 ^ 23 := by rw [e3, e2, hf]; decide
      refine spec_bind (add128 i i3 (by rw [abs_lt, ei, e3]; clear * - b2; omega)) fun i4 e4 => ?_
      refine spec_bind (IScalar.ShiftRight_spec i4 fixed (by simp; omega)) fun c ⟨ec, _⟩ => ?_
      have ec : c.val = (wd acc.val (256 * l.val + j.val) + 2 ^ 23) / 2 ^ 24 := by rw [ec, shr_eq, e4, ei, e3, hf]
      have ed : (IScalar.cast .I64 c).val = c.val := by rw [down64]; exact AllLive.Tie.bmod64 (by rw [ec]; clear * - b2; omega)
      refine spec_bind (vec_index x l (by omega)) fun a1 ea1 => ?_
      step with Refine.Mldsa.read_spec as ⟨i5, e5⟩
      have e5 : i5.val = co x.val (256 * l.val + j.val) := by rw [co_at _ _ _ hj, e5, ea1]
      refine spec_bind (minus64 i5 _ (by rw [abs_lt, e5, ed, ec]; clear * - b1 b2; omega)) fun u eu => ?_
      refine spec_bind (vec_index_mut z l (by omega)) ?_
      rintro ⟨a2, back⟩ ⟨f1, f2⟩
      step as ⟨a3, f3⟩
      exact ⟨(x, acc, back a3), u, rfl, rfl, rfl, by rw [← f1, ← f3]; exact f2 a3, by rw [eu, e5, ed, ec]⟩
    · rintro it it' ⟨a, b, z⟩ e
      simp [share.less_means_loop1_loop0.body, e]
    · rintro ⟨a, b, z⟩ ⟨hJ, hz⟩
      exact (spec_ok _).2 ⟨_, rfl, hJ, hz⟩
  · rintro it it' ⟨a, b, y⟩ e
    simp [share.less_means_loop1.body, e]
  · rintro _ ⟨⟨_, _, y⟩, rfl, ⟨rfl, rfl⟩, hy, h⟩
    exact ⟨rfl, hy, h⟩
/-- The sum of the means, each by the portion of its piece. -/
theorem portions_loop {x : params.Row} {ρ : Row} (h : IsRow x ρ) (s : U64) (held : Slice U64) (residuals : Slice I64)
    (hr : residuals.val.length = 2816 * held.val.length) (hh : ρ.L * held.val.length ≤ 2 ^ 20)
    (hm : ∀ m < held.val.length, 1 ≤ meet held.val s m) (acc : alloc.vec.Vec I128) (ha : acc.val.length = 2816)
    (h0 : ∀ c < 2816, wd acc.val c = 0) : share.less_means_loop0 ⟨0#usize, held.len⟩ x s held residuals acc ⦃ y =>
      y.val.length = 2816 ∧ ∀ c < 2816, |wd y.val c| ≤ 2 ^ 83 ∧
        wd y.val c = ∑ m ∈ range held.val.length, (ρ.L / meet held.val s m : ℕ) * wd residuals.val (2816 * m + c) ⦄ := by
  have big : residuals.val.length ≤ Usize.max := residuals.property
  unfold share.less_means_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec I128) => y.val.length = 2816 ∧ ∀ c < 2816, |wd y.val c| ≤ (ρ.L * k : ℕ) * 2 ^ 63 ∧
    wd y.val c = ∑ m ∈ range k, (ρ.L / meet held.val s m : ℕ) * wd residuals.val (2816 * m + c)) _ _ _ acc (by simp)
    ⟨ha, fun c hc => by simp [h0 c hc]⟩ ?_ ?_
  · rintro m it it' y hlt e ⟨hy, h3⟩
    have hlt : m.val < held.val.length := by simpa using hlt
    obtain ⟨t, back, es, e1, e2⟩ := deref_mut_eq y
    have m1 := hm m.val hlt
    have m2 : meet held.val s m.val ≤ 64 := by
      simpa [meet] using Finset.card_le_card (Finset.inter_subset_right.trans (setOf_sub s.val) :
        setOf (held.val[m.val]!).val ∩ setOf s.val ⊆ _)
    have le : ρ.L * (m.val + 1) ≤ 2 ^ 20 := (Nat.mul_le_mul_left _ hlt).trans hh
    simp only [share.less_means_loop0.body, e, bind_tc_ok, lift, es]
    refine spec_bind (lcm_spec h) fun l hl => spec_bind (slice_index held m hlt) fun U hU => ?_
    refine spec_bind (count_ones_spec _) fun k hk => ?_
    have ek : (UScalar.hcast .I64 k).val = meet held.val s m.val := by
      rw [UScalar.hcast_val_eq, hk, setOf_and, hU]; exact AllLive.Tie.bmod64 (by unfold meet at m2; omega)
    obtain ⟨u, eu, hu⟩ := IScalar.div_spec (x := l) (y := UScalar.hcast .I64 k) (by omega) (by omega)
    rw [hl, ek, Int.tdiv_eq_ediv_of_nonneg (by positivity), ← Int.natCast_div] at hu
    rw [eu, bind_tc_ok]
    refine spec_bind SIZE_spec fun w hw => ?_
    have room : 2816 * m.val + 2816 ≤ residuals.val.length := by rw [hr]; clear * - hlt; omega
    refine spec_bind (Usize.mul_spec (x := w) (y := m) (by rw [hw]; clear * - room big; omega)) fun a ha => ?_
    rw [hw] at ha
    have one (c : ℕ) : |u.val| * |wd residuals.val (a.val + c)| ≤ ρ.L * 2 ^ 63 := by
      refine mul_le_mul ?_ (abs64 _) (abs_nonneg _) (by positivity)
      rw [hu, Nat.abs_cast]; exact_mod_cast Nat.div_le_self _ _
    have sum (c : ℕ) (hc : c < 2816) : |wd t.val c| + |u.val| * |wd residuals.val (a.val + c)| ≤ (ρ.L * (m.val + 1) : ℕ) * 2 ^ 63 := by
      have := (h3 c hc).1
      have := one c
      rw [e1]; push_cast at *; linarith
    refine spec_bind (add_wide_spec t u residuals a (by rw [e1, hy]) (by rw [ha]; exact room) fun c hc =>
      (sum c hc).trans_lt (by clear * - le; omega)) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [e2, r1], fun c hc => ?_⟩
    rw [e2, r2 c hc]
    refine ⟨(abs_add_le _ _).trans (by rw [abs_mul]; exact sum c hc), ?_⟩
    rw [Finset.sum_range_succ, e1, (h3 c hc).2, hu, ha]
  · rintro it it' y e ⟨hy, h3⟩
    simp only [share.less_means_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy, fun c hc => ⟨(h3 c hc).1.trans ?_, by simpa using (h3 c hc).2⟩⟩
    have : ρ.L * held.len.val ≤ 2 ^ 20 := by simpa using hh
    omega
end Refine.RimeWider.Share
