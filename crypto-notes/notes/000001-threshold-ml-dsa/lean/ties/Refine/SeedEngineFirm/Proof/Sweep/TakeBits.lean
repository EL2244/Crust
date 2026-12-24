import Refine.SeedEngineFirm.Proof.Sweep.Cells
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Small
/-! # take for bits and elements of K -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {m len p : ℕ} {e : small.Small} {u : Units} {y : Weights}

theorem bit_at (l : List U64) (a j : ℕ) : bit l (64 * a + j) = (l[a + j / 64]!).val.testBit (j % 64) := by
  rw [bit_eq, show (64 * a + j) / 64 = a + j / 64 by omega, show (64 * a + j) % 64 = j % 64 by omega]
theorem multiple_eq (a b : Usize) : core.num.Usize.is_multiple_of a b = ok (decide (a.val % b.val = 0)) := by
  simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]; rfl
/-- A byte of a word, moved to another place. -/
theorem moved_byte {v a b c : U64} {s t : ℕ} (ha : a.val = v.val >>> s) (hb : b.val = (a &&& 255#u64).val) (hc : c.val = b.val <<< t % U64.size) {j : ℕ}
    (hj : j < 64) : c.val.testBit j = (decide (t ≤ j ∧ j < t + 8) && v.val.testBit (s + (j - t))) := by
  rw [hc, U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hb, UScalar.val_and, Nat.testBit_and, ha,
    Nat.testBit_shiftRight, show (255#u64).val = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : t ≤ j <;> by_cases h' : j < t + 8 <;> simp [h, h', hj] <;> omega
theorem planes_row (W : Words64) (s out : Slice U64) (each w c : Usize) (hc : c.val < m) (hm : m ≤ 8) (hw : each.val ≤ 8 * w.val) (h : each.val < 2 ^ 55)
    (hs : m * each.val ≤ 8 * s.val.length) (ho : out.val.length = m * w.val) (h0 : ∀ l < 64 * w.val, bit out.val (64 * (c.val * w.val) + l) = false) :
    firm.sweep.planes_loop0_loop0 ⟨0#usize, each⟩ s out each w c ⦃ r => r.val.length = m * w.val ∧ ∀ d < m, ∀ l < 64 * w.val, bit r.val (64 * (d * w.val) + l) =
      if d = c.val then decide (l < 8 * each.val) && bit s.val (8 * (c.val * each.val) + l) else bit out.val (64 * (d * w.val) + l) ⦄ := by
  have := umax W
  have := out.property
  have := row_le (n := each.val) hc
  have := row_le (n := w.val) hc
  have : m * each.val ≤ 8 * each.val := Nat.mul_le_mul_right _ hm
  unfold firm.sweep.planes_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * w.val ∧ ∀ d < m, ∀ l < 64 * w.val, bit r.val (64 * (d * w.val) + l) =
    if d = c.val then decide (l < 8 * k) && bit s.val (8 * (c.val * each.val) + l) else bit out.val (64 * (d * w.val) + l)) _ _ _ _ (by simp)
    ⟨ho, fun d _ l hl => by split; (subst d; simpa using h0 l hl); rfl⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨lr, q⟩
    simp only [firm.sweep.planes_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨a, ea⟩
    step as ⟨i2, e2⟩
    refine spec_bind (at_slice s i2 (by omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    refine spec_bind (at_slice r i13 (by omega)) fun i14 e14 => ?_
    step as ⟨i15, e15⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, lr], fun d hd l hl => ?_⟩
    have old := q d hd l hl
    rw [bit_at] at old
    rw [bit_at, hr, Slice.set_val_eq, get_set _ (by omega)]
    by_cases g : d * w.val + l / 64 = i13.val
    · obtain ⟨rfl, g'⟩ := (cell_eq (n := w.val) (by omega) (show i.val / 8 < _ by omega)).1 (g.trans (by rw [e13, e11, e12]))
      rw [if_pos g, if_pos rfl, e15, UScalar.val_or, Nat.testBit_or, e14, ← g, old, if_pos rfl, moved_byte e6 e7 e10 (Nat.mod_lt _ (by omega)), e3]
      by_cases h1 : l < 8 * i.val
      · simp [h1, show l < 8 * (i.val + 1) by omega]; omega
      · by_cases h2 : l < 8 * (i.val + 1)
        · rw [bit_eq, decide_eq_false h1, decide_eq_true h2, decide_eq_true (by omega)]
          simp only [Bool.false_and, Bool.false_or, Bool.true_and]
          congr 2 <;> [congr 1; skip] <;> omega
        · simp [h1, h2]; omega
    · rw [if_neg g, old]
      split
      · subst d; congr 2; exact propext (by omega)
      · rfl
  · rintro it it' r nx h
    simp only [firm.sweep.planes_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem planes_spec (W : Words64) (n count : Usize) (hn : n.val = m) (hm : m ≤ 8) (h : count.val < 2 ^ 56) (s out : Slice U64)
    (hs : m * ((count.val + 7) / 8) ≤ 8 * s.val.length) (ho : out.val.length = m * ((count.val + 63) / 64)) :
    firm.sweep.planes n count s out ⦃ r => r.val.length = m * ((count.val + 63) / 64) ∧ ∀ d < m, ∀ l < count.val,
      bit r.val (64 * (d * ((count.val + 63) / 64)) + l) = bit s.val (8 * d * ((count.val + 7) / 8) + l) ⦄ := by
  unfold firm.sweep.planes
  step as ⟨each, he⟩
  step as ⟨w, hw⟩
  refine spec_bind (Polys.fill_spec out _ rfl) fun o h0 => ?_
  replace he : each.val = (count.val + 7) / 8 := he
  replace hw : w.val = (count.val + 63) / 64 := hw
  rw [← he, ← hw]
  rw [← he] at hs; rw [← hw] at ho
  unfold firm.sweep.planes_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * w.val ∧ ∀ d < m, ∀ l < 64 * w.val, bit r.val (64 * (d * w.val) + l) =
    (decide (d < k ∧ l < 8 * each.val) && bit s.val (8 * (d * each.val) + l))) _ _ _ _ (by simp)
    ⟨by simp [h0, ho], fun d _ l _ => by simp [h0, bit_zeros]⟩ ?_ ?_
  · rintro c it it' r hc nx ⟨lr, q⟩
    simp only [firm.sweep.planes_loop0.body, nx, bind_tc_ok]
    refine spec_bind (planes_row W s r each w c (hn ▸ hc) hm (by omega) (by omega) hs lr fun l hl => by simp [q _ (hn ▸ hc) l hl]) fun r' ⟨l', q'⟩ =>
      (spec_ok _).2 ⟨_, rfl, l', fun d hd l hl => ?_⟩
    rw [q' d hd l hl, q d hd l hl]
    split
    · subst d; simp
    · congr 2; exact propext (by omega)
  · rintro it it' r nx h
    simp only [firm.sweep.planes_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun d hd l hl => by rw [h.2 d hd l (by omega), decide_eq_true (by omega), Bool.true_and, mul_assoc]⟩

theorem clear_spec (count : Usize) (h0 : 0 < count.val) (x : Slice U64) (hx : x.val.length = p * ((count.val + 63) / 64)) :
    firm.sweep.clear count x ⦃ r => r.val.length = x.val.length ∧ ∀ c < p, ∀ l < 64 * ((count.val + 63) / 64),
      bit r.val (64 * (c * ((count.val + 63) / 64)) + l) = (decide (l < count.val) && bit x.val (64 * (c * ((count.val + 63) / 64)) + l)) ⦄ := by
  have := x.property
  unfold firm.sweep.clear
  step as ⟨w, hw⟩
  replace hw : w.val = (count.val + 63) / 64 := hw
  rw [← hw] at hx ⊢
  rw [multiple_eq, bind_tc_ok]
  have : (if decide (count.val % (64#usize).val = 0) = true then ok 0#usize else x.len / w : Result Usize) ⦃ n =>
      n.val = if count.val % 64 = 0 then 0 else p ⦄ := by
    split <;> rename_i c
    · simp_all
    · step as ⟨n, hn⟩
      rw [hn, if_neg (by simpa using c), Slice.len_val, Slice.length, hx, Nat.mul_div_cancel _ (by omega)]
  refine spec_bind this fun n hn => ?_
  unfold firm.sweep.clear_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = x.val.length ∧ ∀ c < p, ∀ l < 64 * w.val, bit r.val (64 * (c * w.val) + l) =
    (decide (k ≤ c ∨ l < count.val) && bit x.val (64 * (c * w.val) + l))) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' r hc nx ⟨lr, q⟩
    have hc : c.val < p ∧ count.val % 64 ≠ 0 := by split at hn <;> omega
    have := row_le (n := w.val) hc.1
    simp only [firm.sweep.clear_loop.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have e1 : i1.val = 2 ^ i.val := by
      rw [e1, Nat.one_shiftLeft, U64.size, U64.numBits, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have := Nat.two_pow_pos i.val
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e4 : i3.val * w.val = c.val * w.val + w.val := by rw [e3]; ring
    step as ⟨i4, e4'⟩
    step as ⟨i5, e5⟩
    refine spec_bind (at_slice r i5 (by omega)) fun i6 e6 => ?_
    step as ⟨i7, e7⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, lr], fun d hd l hl => ?_⟩
    have old := q d hd l hl
    rw [bit_at] at old
    rw [bit_at, hr, Slice.set_val_eq, get_set _ (by omega)]
    by_cases g : d * w.val + l / 64 = i5.val
    · obtain ⟨rfl, g'⟩ := (cell_eq (n := w.val) (c' := c.val) (by omega) (show w.val - 1 < _ by omega)).1 (g.trans (by omega))
      rw [if_pos g, e7, UScalar.val_and, Nat.testBit_and, e6, ← g, old, e2, e1, Nat.testBit_two_pow_sub_one, decide_eq_true (.inl le_rfl), Bool.true_and,
        Bool.and_comm]
      congr 2; exact propext (by omega)
    · rw [if_neg g, old]
      congr 2
      by_cases c' : d = c.val
      · subst d; exact propext (by omega)
      · exact propext (by omega)
  · rintro it it' r nx h
    simp only [firm.sweep.clear_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.1, fun c hc l hl => ?_⟩
    rw [h.2 c hc l hl]
    congr 2; exact propext (by split at hn <;> omega)

theorem take_k (W : Words64) (he : IsSmall e m) (hu : IsUnits m u y) (count n a k : Usize) (words : zeroize.Zeroizing (alloc.vec.Vec U64))
    (h1 : 1 ≤ k.val) (hk : k.val ≤ m) (hl : words.val.val.length = k.val * n.val) (ha : a.val + 4 * count.val ≤ n.val) (hn : n.val < 2 ^ 48)
    {z} (hz : ArePowers m z) : Drawn.take_loop1 ⟨0#usize, count⟩ n e a u words k (alloc.vec.Vec.with_capacity _ count) z ⦃ r => elsK r.val =
      (List.range count.val).map fun i => (∑ b ∈ range 256, gen ^ b * pt m k.val n.val words.val.val (64 * a.val + (256 * i + b))) * y.k ⦄ := by
  have := umax W
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  unfold Drawn.take_loop1
  refine spec_mono (list_loop _ elK _ (fun _ => True) _ _ rfl ?_ ?_) fun r h => h.1
  · intro i it it' v hi nx l
    simp only [Drawn.take_loop1.body, nx, bind_tc_ok, z_read]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (pack_spec z k _ n i3 he.1 hz h1 hk (by simpa using hl) (by omega)) fun k1 g1 =>
      spec_bind (embedK_spec e u1 he hu.1) fun k2 g2 => ?_
    step as ⟨k3, g3⟩
    step as ⟨o, ho⟩
    refine ⟨_, _, rfl, ho, ?_⟩
    rw [g3, g2, g1, filter_true_of_mem fun b hb => by have := mem_range.1 hb; omega, deref_val]
    refine congrArg (· * _) (sum_congr rfl fun b _ => ?_)
    rw [show 64 * i3.val + b = 64 * a.val + (256 * i.val + b) by omega]; rfl
  · intro it it' v nx
    simp only [Drawn.take_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem take_narrow (count n a k w : Usize) (words : zeroize.Zeroizing (alloc.vec.Vec U64)) (hl : words.val.val.length = k.val * n.val)
    (ha : a.val + w.val ≤ n.val) (out : alloc.vec.Vec U64) (ho : out.val.length = k.val * w.val) (part) :
    Drawn.take_loop2 ⟨0#usize, k⟩ n e count a false u words k w out part ⦃ r => r.val.length = k.val * w.val ∧
      ∀ c < k.val, ∀ j < w.val, r.val[c * w.val + j]! = words.val.val[c * n.val + a.val + j]! ⦄ := by
  have := out.property
  have := words.val.property
  unfold Drawn.take_loop2
  refine index_loop _ (fun i (s : Bool × alloc.vec.Vec U64 × zeroize.Zeroizing (alloc.vec.Vec U64)) => s.1 = false ∧ s.2.1.val.length = k.val * w.val ∧
    ∀ c < i, ∀ j < w.val, s.2.1.val[c * w.val + j]! = words.val.val[c * n.val + a.val + j]!) _ _ _ _ (by simp) ⟨rfl, ho, by simp⟩ ?_ ?_
  · rintro c it it' ⟨_, r, pt⟩ hc nx ⟨rfl, lr, q⟩
    dsimp only at lr q
    have := row_le (n := w.val) hc
    have := row_le (n := n.val) hc
    simp only [Drawn.take_loop2.body, nx, bind_tc_ok, Bool.false_eq_true, if_false, z_read]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e3 : i2.val * w.val = c.val * w.val + w.val := by rw [e2]; ring
    step as ⟨i3, e3'⟩
    refine spec_bind (range_vec_mut r i1 i3 (by omega) (by omega)) fun ⟨s, back⟩ ⟨ls, hb⟩ => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine part_vec _ i5 w (by omega) fun s2 h2 l2 => spec_bind (Polys.copy_spec _ s s2 (by omega)) fun s3 h3 =>
      (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb, lr], fun d hd j hj => ?_⟩
    dsimp only
    rw [hb, h3, get_put _ _ (by omega), l2, e1]
    by_cases g : d = c.val
    · subst d; rw [if_pos (by omega), h2, get_part _ _ (by omega)]; congr 1; omega
    · rw [if_neg fun h => g ((Gr.in_plane (c := c.val) (a := 0) (len := w.val) hj (by omega)).1 (by omega)).1]; exact q d (by omega) j hj
  · rintro it it' ⟨_, r, pt⟩ nx ⟨_, h⟩
    simp only [Drawn.take_loop2.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem isE_pow (hm : Degree m) (c : Usize) (hc : c.val < m) : (1#u8 <<< c : Result U8) ⦃ r => IsE m r (zeta m ^ c.val) ⦄ := by
  have := hm.bounds
  step as ⟨r, hr⟩
  have : r.val = 2 ^ c.val := by
    rw [hr, Nat.one_shiftLeft, U8.size, U8.numBits, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨this ▸ Nat.pow_lt_pow_right (by omega) hc, ?_⟩
  rw [this, inE, ← one_mul (2 ^ c.val), digits_shift, digits_one, one_mul]
theorem take_wide (W : Words64) (he : IsSmall e m) (hu : IsUnits m u y) (count n a k w : Usize) (hk : k.val = m) (hw : w.val = (count.val + 63) / 64)
    (words : zeroize.Zeroizing (alloc.vec.Vec U64)) (hl : words.val.val.length = m * n.val) (ha : a.val + (m * ((count.val + 7) / 8) + 7) / 8 ≤ n.val)
    (hn : n.val < 2 ^ 48) (out : alloc.vec.Vec U64) (ho : out.val = List.replicate (m * w.val) 0#u64) (part : zeroize.Zeroizing (alloc.vec.Vec U64))
    (hp : part.val.val.length = m * w.val) : Drawn.take_loop2 ⟨0#usize, k⟩ n e count a true u words k w out part ⦃ r => r.val.length = m * w.val ∧
      ∀ l < count.val, pt m m w.val r.val l =
        y.k * ∑ b ∈ range m, pt m m n.val words.val.val (64 * a.val + (8 * b * ((count.val + 7) / 8) + l)) * zeta m ^ b ⦄ := by
  have := words.val.property
  obtain ⟨m2, m8, -⟩ := he.1.bounds
  have : 2 * ((count.val + 7) / 8) ≤ m * ((count.val + 7) / 8) := Nat.mul_le_mul_right _ m2
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  unfold Drawn.take_loop2
  refine index_loop _ (fun i (s : Bool × alloc.vec.Vec U64 × zeroize.Zeroizing (alloc.vec.Vec U64)) => s.1 = true ∧ s.2.1.val.length = m * w.val ∧
    s.2.2.val.val.length = m * w.val ∧ ∀ l < count.val, lane m w.val s.2.1.val l = ∑ c ∈ range i, y.k * zeta m ^ c *
      ∑ b ∈ range m, bitK (bit words.val.val (64 * (c * n.val) + (64 * a.val + (8 * b * ((count.val + 7) / 8) + l)))) * zeta m ^ b) _ _ _ _ (by simp)
    ⟨rfl, by simp [ho], hp, fun l _ => by simp [lane, ho, bit_zeros]⟩ ?_ ?_
  · rintro c it it' ⟨_, r, pt⟩ hc nx ⟨rfl, lr, lp, q⟩
    dsimp only at lr lp q
    have := row_le (n := n.val) (hk ▸ hc)
    simp only [Drawn.take_loop2.body, nx, bind_tc_ok, if_true, z_read, z_lend]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = m * n.val - i2.val := hl ▸ ls
    refine spec_bind (Polys.lend_vec _) fun ⟨s1, back1⟩ ⟨g1, b1⟩ => spec_bind (planes_spec W k count hk m8 (by omega) s s1 (by omega) (by rw [g1, lp, hw]))
      fun s2 ⟨l2, g2⟩ => spec_bind (Polys.lend_vec _) fun ⟨s3, back3⟩ ⟨g3, b3⟩ => spec_bind (isE_pow he.1 c (hk ▸ hc)) fun i4 e4 =>
      spec_bind (mulE_spec e u1 i4 he hu.1 e4) fun i5 e5 => spec_bind (add_scaled_spec e s3 _ w i5 he e5 (by rw [g3, lr]) (by simp [b1, l2, hw]))
      fun s5 ⟨l5, g5⟩ => (spec_ok _).2 ⟨_, rfl, rfl, by simp [b3, l5], by simp [b1, l2, hw], fun l hl => ?_⟩
    dsimp only
    rw [b3, g5 l (by omega), g3, q l hl, sum_range_succ, deref_val, b1, lane]
    congr 2
    refine sum_congr rfl fun b hb => ?_
    have : bit s2.val (64 * (b * w.val) + l) = bit words.val.val (64 * (c.val * n.val) + (64 * a.val + (8 * b * ((count.val + 7) / 8) + l))) := by
      rw [hw, g2 b (mem_range.1 hb) l hl, hs, bit_eq, get_drop, ← bit_at]; congr 1; omega
    rw [this, bitK]
  · rintro it it' ⟨_, r, pt⟩ nx ⟨_, h1, _, h⟩
    simp only [Drawn.take_loop2.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun l hl => (h l hl).trans ?_⟩
    simp only [hk, Proof.pt, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

end Refine.SeedEngineFirm.Proof.Pass
