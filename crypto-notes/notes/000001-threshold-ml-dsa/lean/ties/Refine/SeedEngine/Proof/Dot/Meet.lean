import Refine.SeedEngine.Proof.Dot.Short
/-! # Sums of products of short entries -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem meet_spec (a b : Slice U64) (h : a.val.length ≤ b.val.length) : terms.dot.meet a b ⦃ r => ∀ j < 64,
    bitK (r.val.testBit j) = ∑ i ∈ range a.val.length, bitK (bit a.val (64 * i + j)) * bitK (bit b.val (64 * i + j)) ⦄ := by
  unfold terms.dot.meet terms.dot.meet_loop
  refine index_loop _ (fun k (r : U64) => ∀ j < 64,
    bitK (r.val.testBit j) = ∑ i ∈ range k, bitK (bit a.val (64 * i + j)) * bitK (bit b.val (64 * i + j))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e p
    have hi : i.val < a.val.length := by simpa using hi
    simp only [terms.dot.meet_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hu, UScalar.val_xor, Nat.testBit_xor, bitK_xor, p j hj, sum_range_succ, hz, UScalar.val_and, Nat.testBit_and, bitK_and, bit_eq, bit_eq,
      Nat.mul_add_div (by norm_num), Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, getElem!_pos a.val _ hi,
      getElem!_pos b.val _ (by omega), hx, hy]
  · rintro it it' s e h
    simp only [terms.dot.meet_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using h⟩

theorem halves_spec (x : U64) (s : Usize) {k : ℕ} (hk : k ≤ 6) (hs : s.val = 2 ^ k) : terms.dot.halves x s ⦃ r => ∀ o < s.val,
    bitK (r.val.testBit o) = ∑ q ∈ range (64 / s.val), bitK (x.val.testBit (q * s.val + o)) ⦄ := by
  unfold terms.dot.halves terms.dot.halves_loop
  refine loop.spec_decr_nat (fun t => t.2.val) (fun t => ∃ j, k ≤ j ∧ j ≤ 6 ∧ t.2.val = 2 ^ j / 2 ∧ ∀ o < 2 ^ j,
    bitK (t.1.val.testBit o) = ∑ q ∈ range (64 / 2 ^ j), bitK (x.val.testBit (q * 2 ^ j + o))) _ _ _ ?_ ⟨6, hk, le_rfl, rfl, by simp⟩
  rintro ⟨y, half⟩ ⟨j, j1, j2, e, p⟩
  dsimp only at e p
  simp only [terms.dot.halves_loop.body]
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  split
  · have ge : 2 ^ k ≤ 2 ^ j / 2 := by rw [← e, ← hs]; scalar_tac
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by rcases j with _ | j <;> simp_all⟩
    have e : half.val = 2 ^ j := by rw [e, pow_succ]; omega
    have kj : k ≤ j := (Nat.pow_le_pow_iff_right (by norm_num)).1 (ge.trans (by rw [pow_succ]; omega) : 2 ^ k ≤ 2 ^ j)
    have le : 2 ^ j ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have pj : 0 < 2 ^ j := Nat.two_pow_pos j
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨h', hh⟩
    refine ⟨⟨j, kj, by omega, by rw [hh, e], fun o ho => ?_⟩, by omega⟩
    have two : 64 / 2 ^ j = 64 / 2 ^ (j + 1) * 2 := by
      have : j ≤ 5 := by omega
      interval_cases j <;> rfl
    rw [hz, UScalar.val_xor, Nat.testBit_xor, bitK_xor, hu, Nat.testBit_shiftRight, e, p o (by rw [pow_succ]; omega),
      p _ (by rw [pow_succ]; omega), two, sum_grid, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_range_succ, sum_range_one]
    congr 3 <;> ring
  · have lt : 2 ^ j / 2 < 2 ^ k := by rw [← e, ← hs]; scalar_tac
    have : j = k := by
      by_contra c
      have : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    subst this
    exact spec_ok _ |>.2 (by rwa [hs])

/-- The first n entries stand, and zeros follow. -/
def Upto (d : Dot) (G : ℕ → K) (len n : ℕ) (l : List U64) : Prop :=
  l.length = len ∧ ∀ i, bitK (bit l i) = if i < n * d.outer.val then G i else 0
theorem copy_entry (W : Words64) {d : Dot} {G len n} (out src : Slice U64) (a : Usize) (p : Upto d G len n out.val) (hl : len < 2 ^ 56)
    (hs : src.val.length < 2 ^ 56) (ha : a.val = n * d.outer.val) (room : a.val + d.outer.val ≤ 64 * len)
    (fits : d.outer.val ≤ 64 * src.val.length) (hg : ∀ o < d.outer.val, bitK (bit src.val o) = G (n * d.outer.val + o)) :
    wire.copy_bits out a src 0#usize d.outer ⦃ r => Upto d G len (n + 1) r.val ⦄ := by
  refine spec_mono (copy_bits_spec W out src a 0#usize d.outer (p.1 ▸ hl) hs (p.1 ▸ room) (by simpa using fits) fun i _ => bitK_inj ?_) ?_
  · rw [p.2, if_neg (by omega), bitK_false]
  rintro r ⟨l, q⟩
  refine ⟨l.trans p.1, fun i => ?_⟩
  rw [q, Nat.add_mul, one_mul, ha]
  split
  · rw [if_pos (by omega), show (0#usize).val = 0 from rfl, Nat.zero_add, hg _ (by omega)]
    congr 1; omega
  · rw [p.2]; split_ifs <;> first | rfl | omega

variable {m : ℕ} {d : Dot} {A B : Table}
theorem meets_at {r c o : ℕ} (hr : r < d.rows.val) (hc : c < d.cols.val) (ho : o < d.outer.val) :
    meets m d A B ((r * d.cols.val + c) * d.outer.val + o) = ∑ b ∈ range d.inner.val, ∑ a ∈ range m, A r b a o * B c b a o := by
  have h1 := plane_le (w := d.cols.val) hr
  have h2 := plane_le (w := d.outer.val) (show r * d.cols.val + c < d.rows.val * d.cols.val by omega)
  rw [meets, if_pos (by omega), Nat.add_comm _ o, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt ho, Nat.zero_add, Nat.add_comm _ c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]

/-- The sum over the parts of a word and over all words of two units. -/
theorem short_sum {rows cols r c o : ℕ} {a b : List U64} (short : d.outer.val ≤ 64) (pa : ShortLaid m rows d a A) (pb : ShortLaid m cols d b B)
    (hr : r < rows) (hc : c < cols) (ho : o < d.outer.val) :
    ∑ q ∈ range (64 / stride d.outer.val), ∑ i ∈ range (m * width d),
      bitK (bit a (64 * (r * (m * width d)) + (64 * i + (q * stride d.outer.val + o)))) *
      bitK (bit b (64 * (c * (m * width d)) + (64 * i + (q * stride d.outer.val + o)))) =
    ∑ t ∈ range d.inner.val, ∑ e ∈ range m, A r t e o * B c t e o := by
  obtain ⟨s1, k, hk, s2⟩ := stride_cases short
  have wd : width d = (d.inner.val * stride d.outer.val + 63) / 64 := by rw [width, if_neg (by omega)]
  generalize hs : stride d.outer.val = s at *
  have hQ : 64 / s * s = 64 := by rw [s2]; interval_cases k <;> rfl
  have pos : 0 < s := by omega
  have many : d.inner.val ≤ width d * (64 / s) := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc, hQ]; omega) pos
  rw [sum_comm, sum_grid, sum_comm (s := range d.inner.val)]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [← sum_filter_add_sum_filter_not (range d.inner.val) fun _ => True]
  simp only [filter_true, not_true, filter_false, sum_empty, add_zero]
  rw [show ∑ t ∈ range d.inner.val, A r t e o * B c t e o =
      ∑ t ∈ range (width d * (64 / s)), if t < d.inner.val then A r t e o * B c t e o else 0 by
    rw [← sum_filter]; congr 1; ext t; simp only [mem_filter, mem_range]; omega, sum_grid]
  refine sum_congr rfl fun j hj => sum_congr rfl fun q hq => ?_
  have hj := mem_range.1 hj
  have := plane_le (w := s) (mem_range.1 hq)
  have t1 : 64 * j + (q * s + o) = o + (j * (64 / s) + q) * s := by rw [Nat.add_mul, Nat.mul_assoc, hQ]; omega
  have x : ∀ i, 64 * (i * (m * width d)) + (64 * (e * width d + j) + (q * s + o)) = 64 * ((i * m + e) * width d) + (64 * j + (q * s + o)) :=
    fun i => by ring
  have p1 := pa.2 r hr e he (64 * j + (q * s + o)) (by omega)
  have p2 := pb.2 c hc e he (64 * j + (q * s + o)) (by omega)
  rw [hs] at p1 p2
  rw [x, x, p1, p2, t1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]
  by_cases g : j * (64 / s) + q < d.inner.val <;> simp [g, ho]

theorem short_row_spec (W : Words64) (a right : Slice U64) (r s : Usize) (d : Dot) (out : Slice U64) {left : List U64} {len : ℕ}
    (hd : DotOk d) (short : d.outer.val ≤ 64) (pa : ShortLaid m d.rows.val d left A) (pb : ShortLaid m d.cols.val d right.val B)
    (hr : r.val < d.rows.val) (hs : s.val = stride d.outer.val) (la : a.val.length = m * width d)
    (ha : ∀ i < 64 * (m * width d), bit a.val i = bit left (64 * (r.val * (m * width d)) + i)) (hl : len < 2 ^ 56)
    (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * len) (p : Upto d (meets m d A B) len (r.val * d.cols.val) out.val) :
    terms.dot.short_row a right r s d out ⦃ x => Upto d (meets m d A B) len ((r.val + 1) * d.cols.val) x.val ⦄ := by
  unfold terms.dot.short_row terms.dot.short_row_loop
  have big := umax W
  have fits : right.val.length ≤ Usize.max := right.property
  obtain ⟨s1, k, hk, s2⟩ := stride_cases short
  have hQ : 64 / s.val * s.val = 64 := by rw [hs, s2]; interval_cases k <;> rfl
  have lw : a.len.val = m * width d := by simp [la]
  have lanes := hd.lanes
  rw [cap_eq] at lanes
  refine index_loop _ (fun c (x : Slice U64) => Upto d (meets m d A B) len (r.val * d.cols.val + c) x.val) _ _ _ out (by simp) p ?_ ?_
  · rintro c it it' x hc e q
    have le := plane_le (w := m * width d) hc
    have h1 := plane_le (w := d.cols.val) hr
    have h2 := plane_le (w := d.outer.val) (show r.val * d.cols.val + c.val < d.rows.val * d.cols.val by omega)
    have h3 : d.rows.val * d.cols.val ≤ d.rows.val * d.cols.val * d.outer.val := Nat.le_mul_of_pos_right _ hd.sizes.1.1
    rw [← Nat.mul_assoc d.cols.val, ← pb.1] at le
    simp only [terms.dot.short_row_loop.body, e, bind_tc_ok]
    have : c.val * a.len.val ≤ Usize.max := by rw [lw]; omega
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have : i3.val * a.len.val = c.val * (m * width d) + m * width d := by rw [e3, lw, Nat.add_mul, one_mul]
    step as ⟨i4, e4⟩
    rw [lw] at e2
    step as ⟨b, g1, g2⟩
    have lb : b.val.length = m * width d := by have : b.val.length = _ := g2; omega
    refine spec_bind (meet_spec a b (by omega)) fun y hy => spec_bind (halves_spec y s hk (hs.trans s2)) fun z hz => ?_
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have : i7.val * d.outer.val ≤ Usize.max := by rw [e7, e6]; omega
    step as ⟨i8, e8⟩
    rw [e7, e6] at e8
    simp only [lift, bind_tc_ok]
    refine spec_bind (copy_entry W x _ i8 q hl (by simp) e8 (by omega) (by simpa using short) fun o ho => ?_) fun x' hx =>
      spec_ok _ |>.2 ⟨_, rfl, hx⟩
    rw [meets_at hr hc ho, ← short_sum short pa pb hr hc ho, ← hs, bit_eq, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine (hz o (by omega)).trans (sum_congr rfl fun q hq => ?_)
    have := plane_le (w := s.val) (mem_range.1 hq)
    rw [hy _ (by omega), la]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [ha _ (by omega), g1, bit_slice (by omega) (by omega), e2]
  · rintro it it' x e h
    simp only [terms.dot.short_row_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by rwa [Nat.add_mul, one_mul]⟩

theorem short_spec (W : Words64) (a b : Slice U64) (d : Dot) (out : Slice U64) (hd : DotOk d) (short : d.outer.val ≤ 64)
    (pa : ShortLaid m d.rows.val d a.val A) (pb : ShortLaid m d.cols.val d b.val B) (hl : out.val.length < 2 ^ 32)
    (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * out.val.length) (hz : ∀ i, bit out.val i = false) :
    terms.dot.short a b d out ⦃ r => r.val.length = out.val.length ∧ ∀ l, bitK (bit r.val l) = meets m d A B l ⦄ := by
  unfold terms.dot.short terms.dot.short_loop
  have big := umax W
  have fits : a.val.length ≤ Usize.max := a.property
  have r1 := hd.sizes.2.1
  have r2 := r1.1
  have r3 := r1.2
  step as ⟨len, hlen⟩
  have hlen : len.val = m * width d := by rw [hlen, Slice.len_val, Slice.length, pa.1, Nat.mul_assoc, Nat.mul_div_cancel_left _ r2]
  refine spec_bind (stride_spec W _ short) fun s hs => ?_
  refine index_loop _ (fun r (x : Slice U64) => Upto d (meets m d A B) out.val.length (r * d.cols.val) x.val) _ _ _ out (by simp)
    ⟨rfl, fun i => by simp [hz]⟩ ?_ ?_
  · rintro r it it' x hr e q
    have le := plane_le (w := m * width d) hr
    rw [← Nat.mul_assoc d.rows.val, ← pa.1] at le
    simp only [terms.dot.short_loop.body, e, bind_tc_ok]
    have : r.val * len.val ≤ Usize.max := by rw [hlen]; omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val * len.val = r.val * (m * width d) + m * width d := by rw [e5, hlen, Nat.add_mul, one_mul]
    step as ⟨i6, e6⟩
    rw [hlen] at e4
    step as ⟨row, g1, g2⟩
    have lr : row.val.length = m * width d := by have : row.val.length = _ := g2; omega
    refine spec_bind (short_row_spec W row b r s d x hd short pa pb hr hs lr
      (fun i hi => by rw [g1, bit_slice (by omega) (by omega), e4]) (by omega) room q) fun x' hx => spec_ok _ |>.2 ⟨_, rfl, hx⟩
  · rintro it it' x e h
    simp only [terms.dot.short_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, h.1, fun l => ?_⟩
    rw [h.2]
    split
    · rfl
    · rw [meets, if_neg ‹_›]

end Refine.SeedEngine.Batch.Proof.Dots
